"""Cuts the small web of each day for https://stillgrove.dev/wordstrand/today/ from that day's Daily in the game.

    python .github/today.py --game C:/path/to/WordstrandR2                                    # what is not there yet
    python .github/today.py --game C:/path/to/WordstrandR2 --first 2027-04-01 --last 2027-04-30
    python .github/today.py --game C:/path/to/WordstrandR2 --check                            # writes nothing

A piece is the web's one or two starts and six or seven of its words to find, all of them in one by the web's own links.
So a blank always comes out beside a word that is found. A riddle's piece has the word the riddle asks for, and a bridge's
piece joins its two ends, so the question over the web gets its answer. Of all such pieces the one with the words that are
easiest to think of wins, as far as it can be drawn on a small phone without strands crossing.

One file a day, wordstrand/today/days/2027-01-01.json, so a visitor gets the words of one day and no other. They are XORed
with the date and put in base64. That keeps an answer from being read by accident, in the browser's tools or in a search
engine. It is no secret and no security: the page itself can read them, so anybody who wants to can as well.

A day that has its file keeps it as long as it agrees with the game's row, for somebody may be playing it. --again cuts it
anew. A Daily that can't be cut stops everything with its reason, and then nothing is written. The game's folder is only
read. Needs Pillow, to know how wide a word is."""

import argparse
import base64
import datetime
import json
import math
import random
import struct
import sys
import zlib
from collections import Counter
from functools import cache
from multiprocessing import Pool
from pathlib import Path

sys.dont_write_bytecode = True  # (The game's tools are imported from a folder that is not ours to write in.)

SITE = Path(__file__).resolve().parents[1]
OUT = SITE / "wordstrand/today/days"
FONT = SITE / "wordstrand/assets/ink-vessel.ttf"
FIRST, LAST = "2027-01-01", "2027-03-31"

# How many words there are to find, and how many strands still make a picture and not a tangle.
FIND = (6, 7)
STRANDS = 13
# Pieces kept while they grow a word at a time, and how many of the best are drawn.
BEAM = 400
DRAWN = 8

# The room the web has on a phone 360 px wide, and on a computer: width, height, a word's height, letter size, room beside
# the letters, a letter's room while it is a dot or a dash. These are the page's own (wordstrand/today/index.html).
PHONE = (338.0, 250.0, 34.0, 14.08, 12.0, 13.0)
DESK = (518.0, 330.0, 38.0, 16.0, 15.0, 16.0)
EDGE = 6.0
GAP = (9.0, 11.0)
STEPS = 9000
TRIES = 3


class Uncut(Exception):
    """Why a Daily gives no piece."""


# ---- The game's rows ------------------------------------------------------------------------------------------------------


def tools(game: Path) -> tuple:
    """The game's own tools: what lands a word and what is close to it is theirs to say."""
    path = str(game / "tools/webs")
    if path not in sys.path:
        sys.path.insert(0, path)
    import build_webs
    import web_files
    return build_webs, web_files


def row_of(game: Path, day: str) -> dict:
    path = game / f"tools/webs/daily/{day}.json"
    if not path.exists():
        raise Uncut("the game has no Daily for it")
    return json.loads(path.read_text(encoding="utf-8"))


def beside(links: list) -> dict:
    out: dict = {}
    for link in links:
        a, b = link.split("-")
        out.setdefault(a, set()).add(b)
        out.setdefault(b, set()).add(a)
    return out


# ---- Which words ----------------------------------------------------------------------------------------------------------


def thinks_of(said: dict, a: str, b: str) -> float:
    """How likely `a` brings `b` to mind, from what people say first to a word (the game's words/first)."""
    there, back = said.get(a, []), said.get(b, [])
    return max(0.55 * math.exp(-there.index(b) / 7) if b in there else 0.05,
               0.35 * math.exp(-back.index(a) / 7) if a in back else 0.05)


def worth(row: dict, near: dict, said: dict, often: Counter, lot: frozenset) -> float:
    """How good a piece `lot` (starts and all) is for somebody who has never seen the game."""
    find = [w for w in lot if w not in row["starts"]]
    if not find:
        return 0.0
    best = set(row.get("best", []))
    total, hardest = 0.0, 1.0
    for word in find:
        missed = 1.0
        for other in near[word] & lot:
            missed *= 1 - thinks_of(said, other, word)
        ease = 1 - missed
        ease += 0.08 if word in best else 0.0
        ease += min(0.12, 0.02 * math.log1p(often[word]))
        ease -= 0.03 * max(0, len(word) - 7)
        total += ease
        hardest = min(hardest, ease)
    strands = sum(len(near[w] & lot) for w in lot) // 2
    rings = strands - len(lot) + 1
    alone = sum(len(near[w] & lot) == 1 for w in find)
    opening = len({w for s in row["starts"] if s in lot for w in near[s] & lot} - set(row["starts"]))
    return (total / len(find) + 0.6 * hardest + 0.04 * min(rings, 4) - 0.03 * alone - 0.08 * max(0, strands - STRANDS)
            + 0.05 * min(opening, 3) + 0.25 * sum(s in lot for s in row["starts"]))


def whole(row: dict, near: dict, lot: frozenset) -> bool:
    """Whether `lot` can stand as a piece: all of it holds together, and the question is answered."""
    starts = [s for s in row["starts"] if s in lot]
    if any(not near[s] & lot - set(row["starts"]) for s in starts):
        return False
    return len(reached(near, lot, starts[:1])) == len(lot) and (row["goal"] != "name" or row["target"] in lot)


def reached(near: dict, lot, begin: list) -> set:
    out, here = set(begin), list(begin)
    while here:
        more = (near[here.pop()] & set(lot)) - out
        out |= more
        here += more
    return out


def ways(near: dict, a: str, b: str, most: int) -> list:
    """The ways over a bridge with at most `most` words between its ends."""
    out, here = [], [(a,)]
    while here:
        way = here.pop()
        for word in near[way[-1]]:
            if word == b:
                out.append(frozenset(way) | {b})
            elif word not in way and len(way) <= most:
                here.append((*way, word))
    return out


def pieces(row: dict, said: dict, often: Counter) -> list:
    """The best pieces of a web, the best first."""
    near = beside(row["links"])
    starts = row["starts"]
    if row["goal"] == "join":
        seeds = ways(near, *starts, FIND[1])
    elif row["goal"] == "name":
        seeds = [frozenset([*starts, row["target"]])]
    else:
        # (Two starts are often far apart: what joins them is where a piece with both begins.)
        seeds = [*(frozenset([s]) for s in starts), *(ways(near, *starts, 4) if len(starts) == 2 else [])]
    if not seeds:
        raise Uncut(f"no way of {FIND[1]} words joins {' and '.join(starts)}")
    value = cache(lambda lot: worth(row, near, said, often, lot))
    found: dict = {}
    lots = set(seeds)
    size = min(len(lot) for lot in lots)
    while size <= FIND[1] + len(starts):
        now = sorted((lot for lot in lots if len(lot) == size), key=lambda lot: (-value(lot), sorted(lot)))[:BEAM]
        for lot in now:
            count = len(lot - set(starts))
            if FIND[0] <= count <= FIND[1] and whole(row, near, lot):
                found[lot] = value(lot)
            if count < FIND[1]:
                lots |= {lot | {w} for word in lot for w in near[word] - lot if w not in starts}
        size += 1
    if not found:
        raise Uncut(f"no {FIND[0]} or {FIND[1]} of its words hold together with a start")
    # (The question speaks of both starts: a groom with cold feet needs his groom.)
    if both := [lot for lot in found if lot >= set(starts)]:
        found = {lot: found[lot] for lot in both}
    return sorted(found, key=lambda lot: (-found[lot], sorted(lot)))[:DRAWN]


# ---- Where they stand -----------------------------------------------------------------------------------------------------


@cache
def widths() -> dict:
    """How wide each letter is, for letters 1 px high, the room between them counted."""
    from PIL import ImageFont
    font = ImageFont.truetype(str(FONT), 1000)
    return {chr(c): font.getlength(chr(c)) / 1000 + 0.08 for c in range(65, 91)}


def half(word: str, room: tuple) -> float:
    """Half of the most a word takes, as a blank or found."""
    _, _, _, size, beside_it, cell = room
    return max(sum(widths()[c] for c in word) * size, cell * len(word)) / 2 + beside_it


def cross(a, b, c, d) -> bool:
    def side(p, q, r):
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    return side(a, b, c) * side(a, b, d) < 0 and side(c, d, a) * side(c, d, b) < 0


def through(a, b, at, wide: float, high: float) -> float:
    """How much of the line from `a` to `b` runs over a word of this size at `at`, 0 to 1."""
    low, top = 0.0, 1.0
    for k, size in ((0, wide), (1, high)):
        step, from_ = b[k] - a[k], a[k] - at[k]
        if abs(step) < 1e-9:
            if abs(from_) > size:
                return 0.0
            continue
        one, two = sorted(((-size - from_) / step, (size - from_) / step))
        low, top = max(low, one), min(top, two)
    return max(0.0, top - low)


def drawn(row: dict, lot: frozenset, seed: str) -> tuple:
    """Where the words of a piece stand on a phone, and what is wrong with it (the less the better)."""
    chance = random.Random(seed + " ".join(sorted(lot)))
    names = [*(s for s in row["starts"] if s in lot), *sorted(lot - set(row["starts"]))]
    at_of = {word: k for k, word in enumerate(names)}
    links = [tuple(sorted((at_of[a], at_of[b]))) for a, b in (link.split("-") for link in row["links"]) if a in lot and b in lot]
    wide, high = PHONE[0], PHONE[1]
    halves = [half(word, PHONE) for word in names]
    tall = PHONE[2] / 2
    count = len(names)
    near = [[b if a == k else a for a, b in links if k in (a, b)] for k in range(count)]
    depth = [0 if name in row["starts"] else 9 for name in names]
    if row["goal"] == "join":
        depth = [0, *[9] * (count - 1)]
    for _ in range(count):
        depth = [min(depth[k], *(depth[o] + 1 for o in near[k])) for k in range(count)]
    deepest = max(depth) or 1
    if row["goal"] == "join":
        depth[1] = deepest

    def cost_of(at: list, k: int) -> float:
        """What word `k` has a part in."""
        (x, y), w = at[k], halves[k]
        out = 0.05 * abs(y - (tall + EDGE + (high - 2 * (tall + EDGE)) * depth[k] / deepest))
        for o in range(count):
            if o == k:
                continue
            over_x = w + halves[o] + GAP[0] - abs(at[o][0] - x)
            over_y = 2 * tall + GAP[1] - abs(at[o][1] - y)
            if over_x > 0 and over_y > 0:
                out += 60 + 6 * min(over_x, over_y)
        for o in near[k]:
            length = math.hypot(at[o][0] - x, (at[o][1] - y) * 1.3)
            out += 0.0016 * length * length ** 0.5
            for p in range(count):
                if p not in (k, o) and (over := through(at[k], at[o], at[p], halves[p] + 3, tall + 4)):
                    out += 50 + 120 * over
            for a, b in links:
                if len({a, b, k, o}) == 4 and cross(at[k], at[o], at[a], at[b]):
                    out += 70
                elif (a in (k, o)) != (b in (k, o)):
                    # (Two strands of one word that leave it almost the same way look like one.)
                    mid = a if a in (k, o) else b
                    one, two = o if mid == k else k, b if mid == a else a
                    u = (at[one][0] - at[mid][0], at[one][1] - at[mid][1])
                    v = (at[two][0] - at[mid][0], at[two][1] - at[mid][1])
                    straight = (u[0] * v[0] + u[1] * v[1]) / (math.hypot(*u) * math.hypot(*v) + 1e-6)
                    if straight > 0.94:
                        out += 300 * (straight - 0.94)
        for a, b in links:
            if k not in (a, b) and (over := through(at[a], at[b], at[k], w + 3, tall + 4)):
                out += 50 + 120 * over
        return out

    def held(k: int, x: float, y: float) -> tuple:
        room = halves[k] + EDGE
        return min(max(x, room), wide - room), min(max(y, tall + EDGE), high - tall - EDGE)

    best, least = None, math.inf
    for _ in range(TRIES):
        at = [held(k, chance.uniform(0, wide), high * (depth[k] + chance.random()) / (deepest + 1)) for k in range(count)]
        for step in range(STEPS):
            heat = 30 * (1 - step / STEPS) ** 2 + 0.05
            k = chance.randrange(count)
            was, before = at[k], cost_of(at, k)
            if chance.random() < 0.12:
                # Two words change places.
                o = chance.randrange(count)
                if o == k:
                    continue
                kept = at[o]
                before += cost_of(at, o)
                at[k], at[o] = held(k, *kept), held(o, *was)
                if (more := cost_of(at, k) + cost_of(at, o) - before) > 0 and chance.random() > math.exp(-more / heat):
                    at[k], at[o] = was, kept
                continue
            far = 8 + 90 * (1 - step / STEPS)
            at[k] = held(k, was[0] + chance.gauss(0, far), was[1] + chance.gauss(0, far))
            if (more := cost_of(at, k) - before) > 0 and chance.random() > math.exp(-more / heat):
                at[k] = was
        all_ = sum(cost_of(at, k) for k in range(count))
        if all_ < least:
            best, least = at[:], all_
    return names, links, spread(best, halves), least


def spread(at: list, halves: list) -> list:
    """The web drawn out to fill its room, in the middle of it. Words only get further apart, and what doesn't cross
    doesn't cross afterwards either."""
    wide, high = PHONE[0], PHONE[1]
    tall = PHONE[2] / 2 + EDGE
    ys = [y for _, y in at]
    by = min(1.35, (high - 2 * tall) / max(1.0, max(ys) - min(ys)))
    top = (high - (max(ys) - min(ys)) * by) / 2
    # (The widest it can be: with every word inside, wherever its middle then is.)
    out = 1.0
    for step in range(1, 71):
        more = 1 + step / 200
        if max(x * more + w for (x, _), w in zip(at, halves)) - min(x * more - w for (x, _), w in zip(at, halves)) > wide - 2 * EDGE:
            break
        out = more
    left = min(x * out - w for (x, _), w in zip(at, halves))
    right = max(x * out + w for (x, _), w in zip(at, halves))
    return [(x * out - left + (wide - right + left) / 2, top + (y - min(ys)) * by) for x, y in at]


def bent(names: list, links: list, at: list) -> list:
    """The strands with the point each bends towards. In the game too none is quite straight."""
    out = []
    for a, b in links:
        (ax, ay), (bx, by) = at[a], at[b]
        ways_ = []
        for bow in (0.07, -0.07, 0.12, -0.12, 0.03, -0.03, 0.18, -0.18):
            to = ((ax + bx) / 2 - (by - ay) * bow * 2, (ay + by) / 2 + (bx - ax) * bow * 2)
            bad = sum(over(curve(at[a], to, at[b]), at[k], half(names[k], PHONE) + 3, PHONE[2] / 2 + 3)
                      for k in range(len(names)) if k not in (a, b))
            # (Outwards from the middle of the web looks rounder than inwards.)
            middle = (PHONE[0] / 2, PHONE[1] / 2)
            inward = math.dist(to, middle) < math.dist(((ax + bx) / 2, (ay + by) / 2), middle)
            ways_.append((bad, inward, abs(abs(bow) - 0.07), to))
        out.append((a, b, *min(ways_)[3]))
    return out


def curve(a, to, b, steps: int = 24) -> list:
    return [((1 - t) ** 2 * a[0] + 2 * t * (1 - t) * to[0] + t * t * b[0], (1 - t) ** 2 * a[1] + 2 * t * (1 - t) * to[1] + t * t * b[1])
            for t in (k / steps for k in range(steps + 1))]


def over(points: list, at: tuple, wide: float, high: float) -> int:
    return sum(abs(x - at[0]) < wide and abs(y - at[1]) < high for x, y in points)


# ---- A day's file ---------------------------------------------------------------------------------------------------------


def cut(day: str, game: Path) -> dict:
    """One day's piece, as the page reads it."""
    build, files = tools(game)
    said = build.first_said()
    row = row_of(game, day)
    layout = files.layout(row)
    if layout is None:
        raise Uncut("the game has no layout for it")
    made = build.board(row, layout, said)
    clues = {n["answer"]: n["clue"] for n in made["graph"]["nodes"]}
    for word in row["words"]:
        if not word["clue"].strip():
            raise Uncut(f"{word['word']} has no clue")

    tried = []
    # (How many words bring each word to mind: one a stranger knows is said to many.)
    often = Counter(word for others in said.values() for word in others)
    for place, lot in enumerate(pieces(row, said, often)):
        names, links, at, bad = drawn(row, lot, day)
        # (A hundred is a crossing or a strand under a word, counted from both its ends: worth going three pieces on for.)
        tried.append((bad + 40 * place, names, links, at))
        if bad < 60 and place >= 2:
            break
    _, names, links, at = min(tried, key=lambda one: one[0])

    # In the order they are easiest from what is found: the page offers its blanks so.
    near = beside([f"{names[a]}-{names[b]}" for a, b in links])
    order = [n for n in names if n in row["starts"]]
    while len(order) < len(names):
        order.append(max((n for n in sorted(names) if n not in order and near[n] & set(order)),
                         key=lambda n: (1 - math.prod(1 - thinks_of(said, o, n) for o in near[n] & set(order)), n)))
    lands, close = guesses(build, made)
    replies = made.get("answers", {})
    place = {names[k]: at[k] for k in range(len(names))}
    percent = lambda x, y: (round(100 * x / PHONE[0], 1), round(100 * y / PHONE[1], 1))
    rest = [n for n in clues if n not in names]
    return {
        "day": day,
        "ask": made["premise"],
        "goal": row["goal"],
        "target": row.get("target") or "",
        "starts": sum(n in row["starts"] for n in names),
        "all": len(row["words"]),
        "words": [[n, clues[n], *percent(*place[n]), " ".join(sorted(lands[n] - {n})), " ".join(sorted(close.get(n, ()))),
                   replies.get(n, "")] for n in order],
        "links": [[order.index(names[a]), order.index(names[b]), *percent(x, y)] for a, b, x, y in bent(names, links, at)],
        "later": " ".join(sorted(set().union(*(lands[n] for n in rest)))),
        "good": made["extra_words"],
        "near": made["near"],
        "answers": {word: line for word, line in replies.items() if word not in names},
    }


def guesses(build, made: dict) -> tuple:
    """To each word of the web every guess that lands it, and to each word to find those that are close to it."""
    forms = build.web_rules.forms
    nodes = made["graph"]["nodes"]
    lands = forms.accepted_forms({n["answer"]: [n["answer"], *n["aliases"]] for n in nodes}, {n["answer"]: n["not_forms"] for n in nodes})
    return lands, {n["answer"]: forms.margin_forms(n["margin"], lands, n["not_forms"]) for n in nodes if n["margin"]}


def sealed(piece: dict) -> str:
    text = json.dumps(piece, ensure_ascii=False, separators=(",", ":")).encode()
    key = piece["day"].replace("-", "").encode()
    return json.dumps({"web": base64.b64encode(bytes(b ^ key[k % 8] for k, b in enumerate(text))).decode()}) + "\n"


def opened(day: str, text: str) -> dict:
    key = day.replace("-", "").encode()
    return json.loads(bytes(b ^ key[k % 8] for k, b in enumerate(base64.b64decode(json.loads(text)["web"]))))


# ---- Whether it agrees with the game --------------------------------------------------------------------------------------


def curled(text: str) -> str:
    """The marks a row has from the keyboard, as the game prints them. (Written again here: a check that borrows what it
    checks finds nothing.)"""
    out = ""
    for k, c in enumerate(text):
        out += "’" if c == "'" else c if c != '"' else "“" if not k or text[k - 1] in " (\n" else "”"
    return out


def wrong_with(piece: dict, day: str, row: dict, shipped: dict | None) -> list:
    """What of a day's piece is not in the game's row, or could not be played. `shipped`: the day in the game's own pack."""
    out = []
    starts, own = row["starts"], {w["word"]: w for w in row["words"]}
    names = [w[0] for w in piece["words"]]
    given, find = names[:piece["starts"]], names[piece["starts"]:]
    if piece["day"] != day or row["id"] != "web_d" + day.replace("-", ""):
        out.append("it is another day's")
    if piece["ask"] != curled(row["premise"]):
        out.append(f"its question is not the row's: {piece['ask']}")
    if piece["all"] != len(row["words"]):
        out.append(f"it says the web has {piece['all']} words, the row has {len(row['words'])}")
    if not given or any(n not in starts for n in given) or any(n not in own for n in find) or len({*names}) != len(names):
        return [*out, f"its words are not the row's: {' '.join(names)}"]
    if not FIND[0] <= len(find) <= FIND[1]:
        out.append(f"{len(find)} words to find")
    links = [(names[a], names[b]) for a, b, *_ in piece["links"]]
    here = {tuple(link.split("-")) for link in row["links"]}
    out += [f"{a} and {b} are not linked in the row" for a, b in links if (a, b) not in here and (b, a) not in here]
    out += [f"the link {a}-{b} is missing" for a, b in here if a in names and b in names and (a, b) not in links and (b, a) not in links]
    near = beside([f"{a}-{b}" for a, b in links])
    if any(n not in near for n in names) or len(reached(near, names, given[:1])) < len(names):
        out.append("it doesn't hold together")
    if row["goal"] == "name" and row["target"] not in find:
        out.append(f"the riddle's word {row['target']} is missing")
    if row["goal"] == "join" and len(given) != 2:
        out.append("one of its ends is missing")
    landing = Counter(form for n, _, _, _, lands, *_ in piece["words"] for form in [n, *lands.split()])
    out += [f"{form} lands two words" for form, times in landing.items() if times > 1]
    for n, clue, x, y, lands, close, _ in piece["words"][piece["starts"]:]:
        if not clue or clue != curled(own[n]["clue"]):
            out.append(f"{n}'s clue is not the row's: {clue}")
        out += [f"{n}: {same} lands it in the game" for same in own[n]["same"] if same not in lands.split()]
        out += [f"{n}: {c} is close to it in the game" for c in own[n]["close"]
                if c not in close.split() and c not in piece["later"].split() and c not in landing]
        out += [f"{c} is close to {n} and lands a word too" for c in close.split() if c in landing]
    later = set(piece["later"].split())
    out += [f"{n} is further along in the web and not told" for n in [*own, *starts] if n not in names and n not in later]
    for room in (PHONE, DESK):
        at = [(x * room[0] / 100, y * room[1] / 100, half(n, room)) for n, _, x, y, *_ in piece["words"]]
        out += [f"{names[a]} and {names[b]} stand on each other" for a in range(len(at)) for b in range(a)
                if abs(at[a][0] - at[b][0]) < at[a][2] + at[b][2] + 2 and abs(at[a][1] - at[b][1]) < room[2] + 2]
        out += [f"{names[k]} stands over the edge" for k, (x, _, w) in enumerate(at) if x - w < 0 or x + w > room[0]]
    if shipped is not None:
        told = {n["answer"]: n["clue"] for n in shipped["graph"]["nodes"]}
        out += [f"{n} is not so in the game's own pack" for n, clue, *_ in piece["words"] if told.get(n) != clue]
        if shipped["premise"] != piece["ask"]:
            out.append("its question is another one in the game's own pack")
    return out


def pack(game: Path) -> dict:
    """The Dailies as the game ships them (content/daily_webs.bin), by date."""
    data = (game / "content/daily_webs.bin").read_bytes()
    out = {}
    for k in range(struct.unpack_from("<i", data, 4)[0]):
        date, at, size, _ = struct.unpack_from("<4i", data, 12 + 16 * k)
        out[f"{date // 10000}-{date // 100 % 100:02}-{date % 100:02}"] = json.loads(zlib.decompress(data[at:at + size]))["board"]
    return out


# ---- All of them ----------------------------------------------------------------------------------------------------------


def one(job: tuple) -> tuple:
    day, game = job
    try:
        return day, cut(day, game), ""
    except Uncut as why:
        return day, None, str(why)


def dates(first: str, last: str) -> list:
    begin, end = datetime.date.fromisoformat(first), datetime.date.fromisoformat(last)
    return [str(begin + datetime.timedelta(k)) for k in range((end - begin).days + 1)]


def agrees(day: str, game: Path, packed: dict) -> list:
    path = OUT / f"{day}.json"
    if not path.exists():
        return ["it has no file"]
    try:
        return wrong_with(opened(day, path.read_text(encoding="utf-8")), day, row_of(game, day), packed.get(day))
    except (Uncut, ValueError, KeyError) as why:
        return [f"{type(why).__name__}: {why}"]


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    ask = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ask.add_argument("--game", type=Path, required=True, help="the game's repository")
    ask.add_argument("--first", default=FIRST)
    ask.add_argument("--last", default=LAST)
    ask.add_argument("--check", action="store_true", help="only compare what is there with the game")
    ask.add_argument("--again", action="store_true", help="cut days anew that have a file")
    ask.add_argument("--show", action="store_true", help="print the pieces, answers and all")
    args = ask.parse_args()
    days, packed = dates(args.first, args.last), pack(args.game)
    wrong = {day: agrees(day, args.game, packed) for day in days}

    if not args.check and (todo := [day for day in days if args.again or wrong[day]]):
        with Pool() as pool:
            made = pool.map(one, [(day, args.game) for day in todo], chunksize=1)
        failed = [f"{day}: {why}" for day, piece, why in made if piece is None]
        failed += [f"{day}: {why}" for day, piece, _ in made if piece
                   for why in wrong_with(piece, day, row_of(args.game, day), packed.get(day))]
        if failed:
            sys.exit("today: nothing written.\n" + "\n".join(failed))
        OUT.mkdir(parents=True, exist_ok=True)
        for day, piece, _ in made:
            (OUT / f"{day}.json").write_text(sealed(piece), encoding="utf-8", newline="\n")
        print(f"today: {len(made)} days cut")
        wrong = {day: agrees(day, args.game, packed) for day in days}

    if args.show:
        for day in days:
            piece = opened(day, (OUT / f"{day}.json").read_text(encoding="utf-8"))
            names = [w[0] for w in piece["words"]]
            print(f"\n{day} {piece['ask']}\n  {' '.join(names[:piece['starts']])} >", *names[piece["starts"]:], f"| {len(piece['links'])} strands")
    if any(wrong.values()):
        sys.exit("\n".join(["today: this doesn't agree with the game.", *(f"{day}: {why}" for day in days for why in wrong[day])]))
    size = [(OUT / f"{day}.json").stat().st_size for day in days]
    unpacked = sum(day not in packed for day in days)
    print(f"today: {len(days)} days, {days[0]} to {days[-1]}, agree with the game's rows"
          + (f" ({unpacked} of them are not in its pack)" if unpacked else " and its pack")
          + f"; {sum(size) // len(size)} bytes a day, {max(size)} at most")


if __name__ == "__main__":
    main()

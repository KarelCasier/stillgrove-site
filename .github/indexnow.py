"""Notify IndexNow after the canonical pages are live on GitHub Pages."""
import json
import os
from pathlib import Path
import subprocess
import time
from urllib.error import URLError
from urllib.request import Request, urlopen
from xml.etree import ElementTree

ROOT = "https://stillgrove.dev/"


def pages(before):
    changed = set()
    if before and before.strip("0"):
        changed.update(subprocess.check_output(
            ["git", "diff", "--name-only", before, "HEAD"], text=True
        ).splitlines())
    for item in ElementTree.parse("sitemap.xml").iterfind(".//{*}loc"):
        url = item.text
        if not url.startswith(ROOT) or not url.endswith("/") or ".." in url:
            raise ValueError(f"Unexpected page URL: {url}")
        path = url[len(ROOT):] + "index.html"
        if not changed or "sitemap.xml" in changed or path in changed:
            yield url, Path(path)


def deployed(files):
    # Pages builds independently of this workflow. An HTTP 200 alone may be stale.
    for attempt in range(30):
        try:
            for url, path in files.items():
                with urlopen(url + "?build=" + os.environ["GITHUB_SHA"], timeout=10) as response:
                    if response.read().replace(b"\r\n", b"\n") != path.read_bytes().replace(b"\r\n", b"\n"):
                        break
            else:
                return
        except URLError as exc:
            print(f"Waiting for Pages: {exc}", flush=True)
        time.sleep(15)
    raise SystemExit("Deployment did not match the checkout. No URLs submitted.")


if __name__ == "__main__":
    urls = dict(pages(os.environ.get("BEFORE")))
    if not urls:
        raise SystemExit(0)
    key_file = Path("ba20fec497454ae69d38245b6dd612ac.txt")
    key = key_file.read_text().strip()
    if key != key_file.stem:
        raise ValueError("IndexNow ownership file does not match its name")
    deployed({**urls, ROOT + key_file.name: key_file})
    body = {"host": "stillgrove.dev", "key": key, "urlList": list(urls)}
    req = Request("https://api.indexnow.org/indexnow", json.dumps(body).encode(),
                  {"Content-Type": "application/json; charset=utf-8"})
    with urlopen(req, timeout=30) as reply:
        print(f"IndexNow HTTP {reply.status} for {', '.join(urls)}")
        if reply.status not in (200, 202):
            raise SystemExit("Unexpected IndexNow response")

# org-relay-ics

`org-relay-ics` pulls read-only RFC 5545 `.ics` calendar feeds and local
`.ics` files into Org-mode through
[`org-relay`](https://github.com/cashpw/org-relay).

- Subscribe to Google Calendar private `.ics` links, Apple iCloud, Fastmail,
  Nextcloud, Outlook, public holiday feeds, or local `.ics` files with zero
  OAuth2 setup
- Expand recurring `RRULE`, `EXDATE`, and `RECURRENCE-ID` series inside a
  rolling day window while preserving wall-clock times across DST changes
- Reconcile vanished, canceled, or rescheduled in-window events in memory with
  zero extra HTTP requests while leaving older Org headings untouched
- Keep secret calendar URLs and HTTP headers out of init files, error messages,
  and on-disk sync cursors

## Usage

Install `org-relay` and `org-relay-ics`, then register an ICS source after
`org-relay` loads:

```elisp
(use-package org-relay-ics
  :after org-relay
  :config
  (add-to-list
   'org-relay-sources
   (org-relay-source-create
    :name 'calendar
    :backend (org-relay-ics-create
              :url (lambda () (getenv "CALENDAR_ICS_URL")))
    :target "~/org/calendar.org"
    :conflict-policy :prefer-remote)))
```

Pass `:url` (and optional `:headers`) as a zero-argument function reading
`getenv`, `auth-source`, or a local secret file so private `.ics` links stay
out of your init file and printed struct values.

Run `M-x org-relay-dry-run` to preview planned imports and updates before
modifying files, then run `M-x org-relay-sync-all` to sync. See
[`org-relay`](https://github.com/cashpw/org-relay) for the full command list
and optional `:map` property configuration (for example mapping `location`,
`url`, and `conference-url` extras to Org properties).

### Backend options

| Option | Default | Behavior |
| :--- | :--- | :--- |
| `:url` | required | Feed URL (`https://`, `http://`, `webcal://`, `webcals://`, `file://`), local path, or zero-argument function returning one |
| `:headers` | `nil` | HTTP header alist `((NAME . VALUE) ...)` or zero-argument function returning one |
| `:days-back` | `7` | Non-negative integer days before today for the rolling window start |
| `:days-forward` | `30` | Non-negative integer days after today for the rolling window end |

## Requirements

- GNU Emacs 29.1 or newer
- `org-relay` 0.1.0 or newer
- `plz` 0.9 or newer (lazy-loaded only for HTTP and HTTPS feeds; local files
  never load `plz`)

## Implementation notes

- `webcal://` and `webcals://` URLs rewrite to `https://`; `file://` URLs
  accept an empty host or `localhost`, unhex UTF-8 paths, and read bytes
  literally
- Unfolding removes `\r?\n[ \t]` on raw unibyte bytes before UTF-8 decoding so
  folded multi-byte sequences decode intact; feeds without a closed
  `VCALENDAR` block signal `:invalid-ics`
- Timezone resolution maps UTC aliases, Windows timezone names, `VTIMEZONE`
  `X-LIC-LOCATION`, OS tzdb zones, `VTIMEZONE` `STANDARD` `TZOFFSETTO`, and
  `X-WR-TIMEZONE` before falling back to local time
- Events map to non-TODO Org headings (`owned-fields` defaults to
  `(title start end body)`), with scalar `location`, `url`, and
  `conference-url` populated in item `extras`
- The disposable `:seen` cursor stores only a SHA-256 `:url-hash` and active
  in-window `(remote-id start-epoch end-epoch)` bounds so secret URLs never
  touch disk
- Asynchronous pulls (`org-relay-backend-pull-async`) fetch HTTP feeds via
  async `plz` and offload RFC 5545 parsing and `RRULE` expansion to a batch
  Emacs subprocess by default (`org-relay-ics-async-parse-in-subprocess`),
  falling back to in-process parsing when disabled or when required libraries
  are unavailable on `load-path`

## Development

Run lint and offline ERT tests without `plz` on `load-path`:

```sh
make check ORG_RELAY_DIR=../org-relay
```

Run the full check with `package-lint` and the `plz` adapter tests:

```sh
make check \
  ORG_RELAY_DIR=../org-relay \
  PLZ_DIR=/path/to/plz \
  PACKAGE_LINT_DIR=/path/to/package-lint
```

## License

GPL-3.0-or-later. See [LICENSE](LICENSE).

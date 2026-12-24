# Sands–Sauer–Woodrow Theorem (Two Colours) in Lean 4

A verified 45-line Lean 4 proof of the two-colour Sands–Sauer–Woodrow theorem (`SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours`), formatted to match the statement in `google-deepmind/formal-conjectures` (`FormalConjectures/Other/SandsSauerWoodrow.lean` at commit `62916908758a8a28cb3cd28fb04376243a05757a`).

## Statement

In any finite tournament whose arcs are coloured with two colours, there exists a vertex that can reach every other vertex by a monochromatic directed path (Sands, Sauer, and Woodrow, 1982).

## Verification

- Compiles with Lean `v4.36.0` and Mathlib `v4.36.0` with zero errors and zero `sorry` in `two_colours`.
- `#print axioms` reports only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Passed `leanchecker` and local lint checks.
- Note: a full `lake build` of the upstream `formal-conjectures` repository was not run.

## Files

- `SandsSauerWoodrow.lean` — patched `FormalConjectures/Other/SandsSauerWoodrow.lean` (statement, attributes, and docstring unchanged).
- `SandsSauerWoodrowTwoColours.lean` — standalone Lean file.
- `two_colours.patch` — unified diff against `google-deepmind/formal-conjectures` commit `62916908`.
- `lean-toolchain` — pinned Lean toolchain (`leanprover/lean4:v4.36.0`).

## AI Disclosure

The Lean 4 proof and documentation in this repository were produced with an AI assistant (Grok Bot) at the direction of Cindy Fenty (`@Nursec22b`) and checked by the Lean 4 kernel. Hosted here rather than opened as an automated pull request to respect upstream contributor guidelines.

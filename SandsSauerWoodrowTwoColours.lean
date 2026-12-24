/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-! Standalone check. The two definitions are copied verbatim from formal-conjectures at commit
`62916908758a8a28cb3cd28fb04376243a05757a`. -/

namespace Digraph
variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- In a finite tournament whose arcs are coloured with two colours, some vertex reaches every
other vertex by a monochromatic directed path [SSW82]. -/
theorem sands_sauer_woodrow.variants.two_colours {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (c : V → V → Fin 2) (hG : G.IsTournament) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  -- Induct on `S`: every nonempty set `S` of vertices has a member that reaches all of `S` in `G`.
  suffices H : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, ∀ w ∈ S, MonoReachable G c v w by
    simpa using H Finset.univ Finset.univ_nonempty
  classical
  refine Finset.strongInduction fun S ih hS ↦ ?_
  obtain ⟨x, hx⟩ := hS
  by_contra! hno
  -- By induction, some `f x ∈ S` reaches all of `S` except `x`.
  have hf : ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ (∀ w ∈ S, w ≠ x → MonoReachable G c y w) ∧
      ¬ MonoReachable G c y x := fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := hno x hx
    have hwx : w ≠ x := fun h ↦ hxw (h ▸ ⟨0, .refl⟩)
    obtain ⟨y, hy, hyS⟩ := ih _ (Finset.erase_ssubset hx) ⟨w, Finset.mem_erase.2 ⟨hwx, hw⟩⟩
    have hr : ∀ w ∈ S, w ≠ x → MonoReachable G c y w := fun w hw h ↦
      hyS w (Finset.mem_erase.2 ⟨h, hw⟩)
    obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨z, hz, hyz⟩ := hno y hy
    exact ⟨y, hy, hyx, hr, by_contra fun h ↦
      hyz (if e : z = x then e ▸ not_not.1 h else hr z hz e)⟩
  choose! f hfS hne hr hnr using hf
  have hadj : ∀ x ∈ S, G.Adj x (f x) := fun x hx ↦
    (hG.2 x _ (hne x hx).symm).2 fun h ↦ hnr x hx ⟨_, .single ⟨h, rfl⟩⟩
  -- If the arcs `x → f x → f (f x)` had two colours, a path from `f (f x)` to `x` would extend.
  have hcol : ∀ x ∈ S, c (f x) (f (f x)) = c x (f x) := fun x hx ↦ by
    by_contra hc
    have hy := hfS x hx
    obtain ⟨i, hi⟩ := hr _ hy x hx (hne x hx).symm
    obtain rfl | rfl : i = c x (f x) ∨ i = c (f x) (f (f x)) := by omega
    · exact hnr _ hy ⟨_, hi.tail ⟨hadj x hx, rfl⟩⟩
    · exact hnr x hx ⟨_, .head ⟨hadj _ hy, rfl⟩ hi⟩
  -- So the orbit of `x` under `f` is a monochromatic walk, which must close up.
  have hmem : ∀ k, f^[k] x ∈ S := fun k ↦ Set.MapsTo.iterate (s := (S : Set V)) hfS k hx
  have hc : ∀ k, c (f^[k] x) (f (f^[k] x)) = c x (f x) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hcol _ (hmem k), ih]
  have hpath : ∀ m n, m ≤ n → Relation.ReflTransGen
      (fun a b ↦ G.Adj a b ∧ c a b = c x (f x)) (f^[m] x) (f^[n] x) := fun m n hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact .refl
    | succ n _ ih => exact ih.tail (f.iterate_succ_apply' n x ▸ ⟨hadj _ (hmem n), hc n⟩)
  obtain ⟨m, n, hmn, h⟩ : ∃ m n, m < n ∧ f^[m] x = f^[n] x := by
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ f^[k] x
    exact hmn.lt_or_gt.elim (⟨m, n, ·, h⟩) (⟨n, m, ·, h.symm⟩)
  exact hnr _ (hmem m) ⟨_, by simpa [f.iterate_succ_apply', ← h] using hpath (m + 1) n hmn⟩

end SandsSauerWoodrow

#print axioms SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours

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
module

public import FormalConjecturesUtil

/-!
# Monochromatic reachability and rainbow triangles in tournaments

Sands, Sauer and Woodrow proved that in every finite tournament whose arcs are coloured with two
colours some vertex reaches every other vertex by a monochromatic directed path [SSW82]. They
asked whether the same holds for three colours when there is no rainbow directed triangle, that
is, no directed $3$-cycle whose arcs have three distinct colours. The question is open [GO12],
[AB19].

Shen proved that the answer is yes for any number of colours if rainbow transitive triangles are
also excluded, and that this extra hypothesis is needed for five or more colours [Sh88]. For four
colours there are counterexamples [GR04]. The case with three colours is known when every vertex
meets arcs of at most two colours [GR05], [GS09]. The results of [Sh88], [GR04] and [GR05] are
cited here as summarised in [GS09] and [GO12].

The Open Problem Garden page and [GS09] ask for a vertex that reaches every other vertex, while
[SSW82], [Sh88] and [GO12] ask for a vertex reached from every other vertex. The two forms are
equivalent by reversing all arcs. Here the first form is used throughout.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles)
* [SSW82] Sands, B., Sauer, N., Woodrow, R. (1982). "On monochromatic paths in edge-coloured
  digraphs." *J. Combin. Theory Ser. B* 33, pp. 271--275.
* [Sh88] Shen, M. (1988). "On monochromatic paths in m-coloured tournaments." *J. Combin. Theory
  Ser. B* 45, pp. 108--111.
* [GR04] Galeana-Sánchez, H., Rojas-Monroy, R. (2004). "A counterexample to a conjecture on
  edge-coloured tournaments." *Discrete Math.* 282, pp. 275--276.
* [GR05] Galeana-Sánchez, H., Rojas-Monroy, R. (2005). "Monochromatic paths and at most
  2-coloured arc sets in edge-coloured tournaments." *Graphs Combin.* 21, pp. 307--317.
* [GS09] Georgakopoulos, A., Sprüssel, P. (2009). "On 3-coloured tournaments."
  [arXiv:0904.1967](https://arxiv.org/abs/0904.1967)
* [GO12] Galeana-Sánchez, H., O'Reilly-Regueiro, E. (2012). "Tournaments with kernels by
  monochromatic paths." *Contrib. Discrete Math.* 7(2).
* [AB19] Aikin, J., Bland, A. (2019). "Monochromatic sinks in 3-switched tournaments."
  *Australas. J. Combin.* 73(1), pp. 71--83.
-/

@[expose] public section

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- A rainbow directed triangle: a directed $3$-cycle whose arcs have three distinct colours. -/
def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

@[category API, AMS 5]
theorem monoReachable_refl [Nonempty C] (G : Digraph V) (c : V → V → C) (v : V) :
    MonoReachable G c v v :=
  ⟨Classical.arbitrary C, Relation.ReflTransGen.refl⟩

/--
**The Sands–Sauer–Woodrow problem.** If the arcs of a finite tournament are coloured with three
colours and there is no rainbow directed triangle, is there a vertex that reaches every other
vertex by a monochromatic directed path [SSW82]?
-/
@[category research open, question, AMS 5]
theorem sands_sauer_woodrow :
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3),
      G.IsTournament → ¬ HasRainbowTriangle G c → ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

/-- In a finite tournament whose arcs are coloured with two colours, some vertex reaches every
other vertex by a monochromatic directed path [SSW82]. -/
@[category research solved, AMS 5]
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

/-- **Shen's theorem.** For any number of colours, if a finite tournament has neither a rainbow
directed triangle nor a rainbow transitive triangle, some vertex reaches every other vertex by a
monochromatic directed path [Sh88]. -/
@[category research solved, AMS 5]
theorem sands_sauer_woodrow.variants.shen {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (c : V → V → C) (hG : G.IsTournament) (hcyc : ¬ HasRainbowTriangle G c)
    (htrans : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ c x y ≠ c y z ∧ c y z ≠ c x z ∧
      c x z ≠ c x y) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

namespace FourColours

/-! The counterexample of [GR04] as drawn in Figura 2.13 of N. Sánchez Castro's thesis (UAEMex,
2017), where arc `x → z` has no label and gets the only colour that works. Vertices `u, …, z` are
`0, …, 5`, colours `1, …, 4` are `0, …, 3`, and each vertex `k` reaches all but `k - 1`. -/

/-- The arcs `(a, b, i)`, meaning `a → b` with colour `i`. -/
def arcs : List (Fin 6 × Fin 6 × Fin 4) := [(0, 1, 0), (0, 2, 2), (1, 2, 1), (1, 3, 3),
  (1, 4, 0), (2, 3, 2), (2, 4, 3), (2, 5, 3), (3, 0, 0), (3, 4, 0), (3, 5, 3), (4, 0, 3),
  (4, 5, 1), (5, 0, 2), (5, 1, 1)]

/-- The witness tournament. -/
def G : Digraph (Fin 6) where Adj a b := ∃ i, (a, b, i) ∈ arcs

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (∃ i, (a, b, i) ∈ arcs))

/-- The colour of the arc between `a` and `b`, in either direction. -/
def col (a b : Fin 6) : Fin 4 :=
  (arcs.find? fun e => (e.1, e.2.1) = (a, b) ∨ (e.1, e.2.1) = (b, a)).elim 0 (·.2.2)

/-- Bit `w` of `reach v i` says that `v` reaches `w` along arcs of colour `i`. -/
def reach : Fin 6 → Fin 4 → Nat := ![![19, 1, 13, 1], ![18, 6, 2, 42], ![4, 4, 12, 53],
  ![27, 8, 8, 40], ![16, 54, 16, 17], ![32, 38, 45, 32]]

@[category test, AMS 5]
theorem isTournament : G.IsTournament := by
  refine ⟨?_, ?_⟩ <;> unfold G <;> decide

@[category test, AMS 5]
theorem not_hasRainbowTriangle : ¬ HasRainbowTriangle G col := by
  rintro ⟨x, y, z, -, -, -, h⟩
  revert x y z h
  decide

@[category test, AMS 5]
theorem not_monoReachable_pred (v : Fin 6) : ¬ MonoReachable G col v (v - 1) := by
  rintro ⟨i, h⟩
  have self : ∀ (v : Fin 6) i, (reach v i).testBit v := by decide
  have pred : ∀ (v : Fin 6) i, (reach v i).testBit ↑(v - 1) = false := by decide
  have closed : ∀ v i (a b : Fin 6), (reach v i).testBit a → G.Adj a b → col a b = i →
      (reach v i).testBit b := by decide
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b = i) v w →
      (reach v i).testBit w := fun w hw => by
    induction hw with
    | refl => exact self v i
    | tail _ hab ih => exact closed v i _ _ ih hab.1 hab.2
  simpa [pred] using key _ h

end FourColours

/-- The analogue for four colours is false [GR04]. -/
@[category research solved, AMS 5]
theorem sands_sauer_woodrow.variants.four_colours :
    ¬ ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 4),
      G.IsTournament → ¬ HasRainbowTriangle G c → ∃ v, ∀ w, MonoReachable G c v w := by
  intro h
  obtain ⟨v, hv⟩ := h FourColours.G FourColours.col FourColours.isTournament
    FourColours.not_hasRainbowTriangle
  exact FourColours.not_monoReachable_pred v (hv (v - 1))

/-- The answer is yes when every vertex meets arcs of at most two of the three colours [GR05],
[GS09]. -/
@[category research solved, AMS 5]
theorem sands_sauer_woodrow.variants.two_colours_at_each_vertex {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

/-- The second question on the Open Problem Garden page, due to DeVos: for any number of colours,
if a finite tournament has no rainbow directed cycle of any length, is there a vertex that
reaches every other vertex by a monochromatic directed path? For three colours this is
`sands_sauer_woodrow`. -/
@[category research open, question, AMS 5]
theorem sands_sauer_woodrow.variants.rainbow_cycle :
    ∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C), G.IsTournament →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
      ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

end SandsSauerWoodrow

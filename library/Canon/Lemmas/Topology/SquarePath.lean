/-
Squares of paths and continuous families of loops.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# Squares of paths and continuous families of loops

A continuous map `K` of the square `[0, 1] × [0, 1]` to a space `X` has four edges: the left
edge `u ↦ K (0, u)`, the top edge `s ↦ K (s, 1)`, the bottom edge `s ↦ K (s, 0)` and the right
edge `u ↦ K (1, u)`.  The two ways around its boundary are homotopic with fixed end points
(`Path.Homotopic.of_square`).  This file reads the relation from the left edge and draws two
consequences for families of loops.

## Main results

* `Path.Homotopic.of_square_edges`: if four paths are the edges of `K`, the left edge followed by
  the top edge is homotopic to the bottom edge followed by the right edge.
* `Path.Homotopic.of_continuous_family`: the loops of a jointly continuous family of loops based
  at one point are all homotopic.
* `Path.Homotopic.conj_of_continuous_family`: for a jointly continuous family of loops whose base
  point runs along a path `c`, the first loop is homotopic to `c`, then the last loop, then `c`
  backwards.
-/

open unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- **Square lemma**, read from the left edge.  If the paths `left`, `top`, `bottom` and `right`
are the four edges of a continuous map `K` of the square, then `left` followed by `top` is
homotopic, with fixed end points, to `bottom` followed by `right`. -/
theorem Homotopic.of_square_edges {a b c d : X} (K : C(I × I, X)) {left : Path a b}
    {top : Path b d} {bottom : Path a c} {right : Path c d} (hl : ∀ u, K (0, u) = left u)
    (ht : ∀ s, K (s, 1) = top s) (hb : ∀ s, K (s, 0) = bottom s)
    (hr : ∀ u, K (1, u) = right u) :
    (left.trans top).Homotopic (bottom.trans right) :=
  (Homotopic.of_square K bottom right left top (fun s => (hb s).symm) (fun u => (hr u).symm)
    (fun u => (hl u).symm) fun s => (ht s).symm).symm

/-- The loops of a jointly continuous family of loops based at one point are homotopic to one
another. -/
theorem Homotopic.of_continuous_family {x : X} (L : I → Path x x)
    (hL : Continuous fun p : I × I => L p.1 p.2) (s s' : I) : (L s).Homotopic (L s') := by
  let c : Path s s' := unitInterval.straightPath s s'
  refine ⟨⟨⟨⟨fun p => L (c p.1) p.2, ?_⟩, fun t => ?_, fun t => ?_⟩, fun u t ht => ?_⟩⟩
  · exact hL.comp ((c.continuous.comp continuous_fst).prodMk continuous_snd)
  · change L (c 0) t = L s t
    rw [c.source]
  · change L (c 1) t = L s' t
    rw [c.target]
  · change L (c u) t = L s t
    rcases ht with rfl | rfl
    · rw [(L (c u)).source, (L s).source]
    · rw [(L (c u)).target, (L s).target]

/-- A jointly continuous family of loops whose base point moves along the path `c`: the first
loop is homotopic to the loop that runs along `c`, then around the last loop, then back along
`c`. -/
theorem Homotopic.conj_of_continuous_family {x y : X} (K : C(I × I, X)) {c : Path x y}
    {L₀ : Path x x} {L₁ : Path y y} (h0 : ∀ u, K (0, u) = L₀ u) (h1 : ∀ u, K (1, u) = L₁ u)
    (hb : ∀ s, K (s, 0) = c s) (ht : ∀ s, K (s, 1) = c s) :
    L₀.Homotopic ((c.trans L₁).trans c.symm) := by
  have hsq : (L₀.trans c).Homotopic (c.trans L₁) := Homotopic.of_square_edges K h0 ht hb h1
  have h1 : L₀.Homotopic (L₀.trans (Path.refl x)) := (Homotopic.trans_refl L₀).symm
  have h2 : (L₀.trans (Path.refl x)).Homotopic (L₀.trans (c.trans c.symm)) :=
    Homotopic.hcomp (Homotopic.refl L₀) (Homotopic.trans_symm c).symm
  have h3 : (L₀.trans (c.trans c.symm)).Homotopic ((L₀.trans c).trans c.symm) :=
    (Homotopic.trans_assoc L₀ c c.symm).symm
  have h4 : ((L₀.trans c).trans c.symm).Homotopic ((c.trans L₁).trans c.symm) :=
    Homotopic.hcomp hsq (Homotopic.refl c.symm)
  exact ((h1.trans h2).trans h3).trans h4

end Path

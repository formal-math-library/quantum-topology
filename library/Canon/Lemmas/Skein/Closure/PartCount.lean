/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.Closure.PlusNormalClosure

/-!
# The numbers of ends of the part in the surface of a tangle of the closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`, and let `U` be a plus normal stated tangle of type `ν` of the
closure.  A tangle of `S` whose bands are the part of the bands of `U` in `S` has, over the
boundary side `b`, as many ends as `U` has points on the edge of `b`: the total number of `ν`
on the label of `b`.  The ends of a boundary tangle of `S` are shared between the boundary
sides.

## Main statements

* `Surface.ClosurePattern.endCount_sideSet_of_eq_preimage_incl`: the number of ends over a
  boundary side of the part in the surface of a plus normal tangle of the closure.
* `Surface.ClosurePattern.sum_paramEndCount_sideSet`,
  `Surface.ClosurePattern.sum_endCount_sideSet`: a boundary tangle with `m` arcs has `2 * m`
  ends in all over the boundary sides.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]

/-- Two different boundary sides are disjoint subsets of the glued space. -/
theorem pairwise_disjoint_sideSet :
    Pairwise (Function.onFun Disjoint fun b : BoundarySide side₀ => sideSet b) := fun _ _ hbb =>
  disjoint_left.2 fun _ hz hz' => hbb (eq_of_mem_sideSet hz hz')

/-- **The ends of a boundary tangle are shared between the boundary sides**: a parametrised
boundary tangle with `m` arcs has `2 * m` ends in all over the boundary sides. -/
theorem sum_paramEndCount_sideSet [Fintype (BoundarySide side₀)] {n m : ℕ}
    {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a) :
    ∑ b : BoundarySide side₀, paramEndCount a (sideSet b) = 2 * m := by
  rw [← paramEndCount_iUnion a pairwise_disjoint_sideSet, ← paramEndCount_univ a]
  refine paramEndCount_congr a fun e => ⟨fun _ => mem_univ _, fun _ => ?_⟩
  rw [← boundary_eq_iUnion_sideSet]
  exact h.end_mem e

/-- The number of all ends of a boundary tangle of the glued space is the sum of its numbers of
ends over the boundary sides. -/
theorem sum_endCount_sideSet [Fintype (BoundarySide side₀)] {L : Type*}
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) L) :
    ∑ b : BoundarySide side₀, T.endCount (sideSet b) = T.endCount univ :=
  (T.endCount_univ_eq_sum pairwise_disjoint_sideSet boundary_eq_iUnion_sideSet.subset).symm

variable (P : ClosurePattern side₀) [Finite F]

/-- **The ends of the part in the surface of a plus normal tangle of the closure.**  Let `U` be
a plus normal stated tangle of type `ν` of the closure, and `X` a tangle of the surface, with
any labels, whose bands are the preimage of the bands of `U`.  Then the number of ends of `X`
over the boundary side `b` is the total number of `ν` on the label of `b`. -/
theorem endCount_sideSet_of_eq_preimage_incl (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ')
    {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)} {ν : P.Label → ℕ × ℕ}
    (hU : IsPlusNormal (P.triangulation hsurj) χ' U ν) {L : Type*}
    {X : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) L}
    (hX : X.1.1 = Prod.map P.incl id ⁻¹' U.1.1) (b : BoundarySide side₀) :
    X.endCount (sideSet b) =
      (ν (Label.old (side₀ b.1.1 b.1.2))).1 + (ν (Label.old (side₀ b.1.1 b.1.2))).2 := by
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs₀.out
  obtain ⟨Y, hY, -⟩ := X.exists_eq_fst_and_snd_eq_empty
  obtain ⟨ν₁, hν₁, htot, -⟩ :=
    P.exists_isPlusNormal_of_eq_preimage_incl hsurj hχ' hχ hU (hY.trans hX)
  rw [← edgeSet_ofSide_side hsurj b, ← htot]
  exact hν₁.endCount_edgeSet hχ hY.symm (isBoundaryEdge_ofSide_side hsurj b)

end ClosurePattern

end Surface

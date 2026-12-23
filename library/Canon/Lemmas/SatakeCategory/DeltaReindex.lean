/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice

/-!
# Renumbering the coordinates of a delta module

## Main results

* `ClassicalLanglands.deltaRelations_reindex`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n m : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The frame of renumbered coordinates has the renumbered derivations. -/
theorem differentialFrameOn_reindex_op (σ : Fin n ≃ Fin m) (i : Fin n) :
    (differentialFrameOn X hU (c.reindex σ)).op (σ i) = (differentialFrameOn X hU c).op i := by
  refine evalOperators_injective X hU (Subtype.ext (LinearMap.ext fun a => ?_))
  refine (differentialFrameOn_op_apply X hU (c.reindex σ) (σ i) a).trans
    (Eq.trans ?_ (differentialFrameOn_op_apply X hU c i a).symm)
  rw [CoordinateSystem.deriv_reindex, Equiv.symm_apply_apply]

/-- The delta module only depends on the coordinates as a set. -/
theorem deltaRelations_reindex (σ : Fin n ≃ Fin m) (S : Set (Fin n)) :
    deltaRelations hU (c.reindex σ) (σ '' S) = deltaRelations hU c S := by
  rw [deltaRelations, deltaRelations, ← Equiv.image_compl, ← Set.image_comp, ← Set.image_comp]
  refine congrArg₂ (fun s t => Submodule.span _ (s ∪ t)) (Set.image_congr fun i _ => ?_)
    (Set.image_congr fun i _ => differentialFrameOn_reindex_op hU c σ i)
  simp only [Function.comp_apply, coe_differentialFrameOn_coeff, CoordinateSystem.reindex_coord,
    Equiv.symm_apply_apply]

end ClassicalLanglands

end

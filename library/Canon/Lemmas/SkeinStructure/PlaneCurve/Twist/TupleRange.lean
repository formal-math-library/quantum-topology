/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AffineSystem
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleSubspace

/-!
# The coordinates of tuples of subspaces

An orthogonal projector that vanishes off the blocks is the projector of a tuple, so the
coordinates of tuples of subspaces form a constructible set.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_range_tupleSubspace`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The coordinates of the tuples of subspaces form a constructible set. -/
theorem isConstructible_range_tupleSubspace :
    IsConstructible (range fun F : β → Submodule ℂ (ι → ℂ) =>
      subspaceCoord (tupleSubspace F)) := by
  classical
  have h : IsConstructible {x : (β × ι) × (β × ι) × Bool → ℝ |
      x ∈ range (subspaceCoord : Submodule ℂ (β × ι → ℂ) → _) ∧
        ∃ g : Unit → ℂ, (∀ t : (β × ι) × (β × ι),
          (if t.1.1 = t.2.1 then 0 else toMatrix x t.1 t.2) = 0) ∧
            MvPolynomial.eval g 1 ≠ 0} :=
    isConstructible_setOf_exists_affine isAlgebraic_range_subspaceCoord.isConstructible
      (φ := fun t : (β × ι) × (β × ι) => fun x (_ : Unit → ℂ) =>
        if t.1.1 = t.2.1 then 0 else toMatrix x t.1 t.2)
      (fun t => by
        by_cases ht : t.1.1 = t.2.1
        · simpa [ht] using
            (IsRationalOn.const 0 (range (subspaceCoord (ι := β × ι)))).isAffineOn (ι := Unit)
        · simpa [ht] using (isRationalOn_toMatrix id
            (range (subspaceCoord (ι := β × ι))) t.1 t.2).isAffineOn (ι := Unit)) 1
  convert h using 1
  ext x
  simp only [mem_range, mem_ofPred_eq, map_one, ne_eq, one_ne_zero, not_false_eq_true, and_true,
    exists_const]
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨⟨_, rfl⟩, fun t => ?_⟩
    rw [subspaceCoord_tupleSubspace, toMatrix_matrixCoord, tupleProjector]
    split_ifs <;> rfl
  · rintro ⟨⟨W, rfl⟩, hoff⟩
    set p := toMatrix (subspaceCoord W)
    have hp : p = tupleProjector fun a => componentMatrix a (subspaceCoord W) := by
      ext ⟨a, i⟩ ⟨a', k⟩
      by_cases ha : a = a'
      · subst ha
        simp [tupleProjector, componentMatrix, p]
      · have := hoff ((a, i), (a', k))
        rw [if_neg ha] at this
        simp [tupleProjector, ha, this, p]
    have hblock : ∀ a, componentMatrix a (subspaceCoord W) * componentMatrix a (subspaceCoord W) =
        componentMatrix a (subspaceCoord W) ∧
          (componentMatrix a (subspaceCoord W))ᴴ = componentMatrix a (subspaceCoord W) := by
      intro a
      refine ⟨?_, ?_⟩
      · ext i k
        have h := congrFun (congrFun (toMatrix_subspaceCoord_mul_self W) (a, i)) (a, k)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a] at h
        · exact h
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ => ?_
          have := hoff ((a, i), (b, j))
          rw [if_neg (Ne.symm hb)] at this
          simp [p, this]
        · simp
      · rw [componentMatrix, Matrix.conjTranspose_submatrix,
          conjTranspose_toMatrix_subspaceCoord]
    choose F hF using fun a => (range_subspaceCoord (ι := ι)).ge
      (show matrixCoord (componentMatrix a (subspaceCoord W)) ∈ _ from hblock a)
    refine ⟨F, ?_⟩
    rw [subspaceCoord_tupleSubspace]
    simp only [hF, toMatrix_matrixCoord]
    rw [← hp]
    exact matrixCoord_toMatrix _

end SkeinStructure.PlaneCurve

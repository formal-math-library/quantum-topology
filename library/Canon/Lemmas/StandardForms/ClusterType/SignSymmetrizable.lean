/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.RingTheory.ClusterAlgebra.Geometric
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# Sign conditions and symmetrizers

A sign-skew-symmetric matrix whose Cartan counterpart has finite type is skew-symmetrizable: a
symmetrizer of the counterpart is one of the matrix, since opposite signs turn the symmetry of
the absolute values into skew-symmetry.

## Main results

* `StandardForms.ClusterType.isSkewSymmetrizable_of_isFiniteTypeCartan`: that implication.
-/

namespace StandardForms.ClusterType

open Matrix Cluster Cluster.FiniteType

/-- A sign-skew-symmetric matrix with Cartan counterpart of finite type is skew-symmetrizable. -/
theorem isSkewSymmetrizable_of_isFiniteTypeCartan {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℤ} (hB : IsSignSkewSymmetric B)
    (h : B.cartanCounterpart.IsFiniteTypeCartan) : B.IsSkewSymmetrizable := by
  obtain ⟨d, hd, hsymm⟩ := exists_symmetrizer_of_isFiniteType
    (cartanMatrixIsFiniteType_of_minors_pos (cartanCounterpart_self B)
      (fun _ _ hij => cartanCounterpart_nonpos B hij) (fun i j => (h.1.eq_zero_iff i j).1)
      (minors_pos h))
  refine ⟨d, hd, fun i j => ?_⟩
  rcases hB i j with ⟨h0, h0'⟩ | hneg
  · simp [h0, h0']
  have hij : i ≠ j := by
    rintro rfl
    exact absurd hneg (not_lt.2 (mul_self_nonneg _))
  have hab := hsymm i j
  rw [cartanCounterpart_of_ne B hij, cartanCounterpart_of_ne B hij.symm] at hab
  rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1, abs_of_neg h2] at hab
    linarith
  · rw [abs_of_neg h1, abs_of_pos h2] at hab
    linarith

end StandardForms.ClusterType

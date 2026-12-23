import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Vector spaces with a complex structure have even dimension

* `LinearMap.even_finrank_of_comp_self_eq_neg_id`: a finite-dimensional real vector space with an
  endomorphism squaring to `-1` has even dimension.
-/

/-- A finite-dimensional real vector space with an endomorphism squaring to `-1` has even
dimension: `det A ^ 2 = (-1) ^ dim`. -/
theorem LinearMap.even_finrank_of_comp_self_eq_neg_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (h : A ∘ₗ A = -LinearMap.id) :
    Even (Module.finrank ℝ V) := by
  have hdet : LinearMap.det A * LinearMap.det A = (-1) ^ Module.finrank ℝ V := by
    rw [← LinearMap.det_comp, h, ← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (LinearMap.det A)]

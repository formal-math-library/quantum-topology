import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Frobenius norm as an explicit sum

The statements on approximation of unitary matrices measure a complex matrix `A` by the explicit
sum `∑ i, ∑ j, Complex.normSq (A i j)`, the square of its Frobenius norm. This file links the sum
with Mathlib's Frobenius norm (`frobenius_norm_sq`), writes it as the trace of `Aᴴ * A`
(`coe_sum_normSq_eq_trace`) and shows that multiplication by a unitary matrix on either side does
not change it (`frobenius_norm_mul_unitary`, `frobenius_norm_unitary_mul`).
-/

open Matrix

namespace UnitaryApprox

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The sum of `Complex.normSq` over the entries of a complex matrix `A` is the trace of
`Aᴴ * A`. -/
theorem coe_sum_normSq_eq_trace (A : Matrix m n ℂ) :
    ((∑ i, ∑ j, Complex.normSq (A i j) : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [Matrix.trace, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The square of the Frobenius norm of a complex matrix is the sum of `Complex.normSq` over its
entries. -/
theorem frobenius_norm_sq (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq]

/-- Multiplying on the right by a unitary matrix keeps the Frobenius norm. -/
theorem frobenius_norm_mul_unitary [DecidableEq n] (A : Matrix m n ℂ) {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖A * U‖ = ‖A‖ := by
  have h : ‖A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq, frobenius_norm_sq]
    apply Complex.ofReal_injective
    rw [coe_sum_normSq_eq_trace, coe_sum_normSq_eq_trace, Matrix.conjTranspose_mul,
      Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      ← Matrix.star_eq_conjTranspose U, Matrix.mem_unitaryGroup_iff.1 hU, Matrix.one_mul,
      Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Multiplying on the left by a unitary matrix keeps the Frobenius norm. -/
theorem frobenius_norm_unitary_mul [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) : ‖U * A‖ = ‖A‖ := by
  have h : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq, frobenius_norm_sq]
    apply Complex.ofReal_injective
    rw [coe_sum_normSq_eq_trace, coe_sum_normSq_eq_trace, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.star_eq_conjTranspose U,
      Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end Frobenius

end UnitaryApprox

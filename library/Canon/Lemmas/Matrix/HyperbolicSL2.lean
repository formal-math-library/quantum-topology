/-
Two-by-two integer matrices of determinant one whose trace has absolute value above two.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Hyperbolic matrices in `SL₂(ℤ)`

A two-by-two matrix `A` of determinant one satisfies `A² = tr A • A - 1`, so the traces of its
powers obey `tr A^(k+2) = tr A · tr A^(k+1) - tr A^k`.  For an integer matrix with `|tr A| > 2`
(a hyperbolic matrix) the absolute values of these traces increase strictly, hence no positive
power of `A` is the identity and no positive power fixes a non-zero vector up to sign.

## Main results

* `Matrix.mul_self_fin_two_of_det_eq_one`: `A * A = tr A • A - 1`.
* `Matrix.trace_pow_add_two_fin_two`: the recursion for the traces of the powers.
* `Matrix.two_lt_abs_trace_pow`: `2 < |tr A|` implies `2 < |tr A^k|` for all `k ≥ 1`.
* `Matrix.pow_ne_one_of_two_lt_abs_trace`: no positive power of a hyperbolic matrix is `1`.
* `Matrix.eq_zero_of_pow_mulVec_eq`: a vector fixed up to sign by a positive power of a
  hyperbolic matrix is zero.
-/

namespace Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- The Cayley–Hamilton identity for a two-by-two matrix of determinant one:
`A * A = tr A • A - 1`. -/
theorem mul_self_fin_two_of_det_eq_one (A : Matrix (Fin 2) (Fin 2) R) (h : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, sub_apply,
      smul_apply, smul_eq_mul, one_apply_eq]
    linear_combination (-1 : R) * h
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two,
      sub_apply, smul_apply, smul_eq_mul, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two,
      sub_apply, smul_apply, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    ring
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, sub_apply,
      smul_apply, smul_eq_mul, one_apply_eq]
    linear_combination (-1 : R) * h

/-- The traces of the powers of a two-by-two matrix of determinant one satisfy
`tr A^(k+2) = tr A * tr A^(k+1) - tr A^k`. -/
theorem trace_pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (h : A.det = 1) (k : ℕ) :
    (A ^ (k + 2)).trace = A.trace * (A ^ (k + 1)).trace - (A ^ k).trace := by
  have h1 : A ^ (k + 2) = A.trace • A ^ (k + 1) - A ^ k := by
    rw [pow_add, pow_two, mul_self_fin_two_of_det_eq_one A h, mul_sub, mul_one, mul_smul_comm,
      ← pow_succ]
  rw [h1, trace_sub, trace_smul, smul_eq_mul]

/-- A vector fixed by a two-by-two matrix `B` is annihilated by `2 - tr B` when `det B = 1`, and
a vector sent to its negative is annihilated by `2 + tr B`. -/
theorem det_sub_one_fin_two (B : Matrix (Fin 2) (Fin 2) R) (h : B.det = 1) :
    (B - 1).det = 2 - B.trace := by
  rw [det_fin_two] at h
  rw [det_fin_two, trace_fin_two]
  simp only [sub_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
    one_ne_zero, sub_zero]
  linear_combination h

theorem det_add_one_fin_two (B : Matrix (Fin 2) (Fin 2) R) (h : B.det = 1) :
    (B + 1).det = 2 + B.trace := by
  rw [det_fin_two] at h
  rw [det_fin_two, trace_fin_two]
  simp only [add_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
    one_ne_zero, add_zero]
  linear_combination h

end CommRing

variable (A : Matrix (Fin 2) (Fin 2) ℤ)

/-- For an integer two-by-two matrix of determinant one with `2 < |tr A|`, the absolute values of
the traces of the powers of `A` increase strictly, starting from `|tr A⁰| = 2`. -/
theorem abs_trace_pow_lt_succ (h : A.det = 1) (ht : 2 < |A.trace|) (k : ℕ) :
    |(A ^ k).trace| < |(A ^ (k + 1)).trace| ∧ 2 < |(A ^ (k + 1)).trace| := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_add, pow_one]
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by simp
    rw [h2]
    exact ⟨by simpa using ht, ht⟩
  | succ k ih =>
    have hrec := trace_pow_add_two_fin_two A h k
    have h3 : 3 ≤ |A.trace| := ht
    have h1 : |A.trace| * |(A ^ (k + 1)).trace| - |(A ^ k).trace| ≤ |(A ^ (k + 2)).trace| := by
      rw [hrec, ← abs_mul]
      have := abs_sub_abs_le_abs_sub (A.trace * (A ^ (k + 1)).trace) ((A ^ k).trace)
      linarith
    have h4 : 3 * |(A ^ (k + 1)).trace| ≤ |A.trace| * |(A ^ (k + 1)).trace| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h5 : |(A ^ (k + 1)).trace| < |(A ^ (k + 1 + 1)).trace| := by
      show |(A ^ (k + 1)).trace| < |(A ^ (k + 2)).trace|
      linarith [ih.1, ih.2]
    exact ⟨h5, lt_trans ih.2 h5⟩

/-- For an integer two-by-two matrix of determinant one with `2 < |tr A|`, every positive power
of `A` has a trace of absolute value greater than two. -/
theorem two_lt_abs_trace_pow (h : A.det = 1) (ht : 2 < |A.trace|) {k : ℕ} (hk : 0 < k) :
    2 < |(A ^ k).trace| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (abs_trace_pow_lt_succ A h ht k).2

/-- No positive power of an integer two-by-two matrix of determinant one with `2 < |tr A|` is
the identity. -/
theorem pow_ne_one_of_two_lt_abs_trace (h : A.det = 1) (ht : 2 < |A.trace|) {k : ℕ}
    (hk : 0 < k) : A ^ k ≠ 1 := by
  intro h1
  have h2 := two_lt_abs_trace_pow A h ht hk
  rw [h1] at h2
  simp at h2

/-- A vector which a positive power of an integer two-by-two matrix of determinant one with
`2 < |tr A|` fixes or sends to its negative is zero. -/
theorem eq_zero_of_pow_mulVec_eq (h : A.det = 1) (ht : 2 < |A.trace|) {k : ℕ} (hk : 0 < k)
    {v : Fin 2 → ℤ} (hv : (A ^ k).mulVec v = v ∨ (A ^ k).mulVec v = -v) : v = 0 := by
  have hdet : (A ^ k).det = 1 := by rw [det_pow, h, one_pow]
  have h2 := two_lt_abs_trace_pow A h ht hk
  by_contra hv0
  rcases hv with hv | hv
  · have h3 : (A ^ k - 1).det = 0 :=
      exists_mulVec_eq_zero_iff.1 ⟨v, hv0, by rw [sub_mulVec, one_mulVec, hv, sub_self]⟩
    rw [det_sub_one_fin_two _ hdet] at h3
    have h4 : (A ^ k).trace = 2 := by linarith
    rw [h4] at h2
    simp at h2
  · have h3 : (A ^ k + 1).det = 0 :=
      exists_mulVec_eq_zero_iff.1 ⟨v, hv0, by rw [add_mulVec, one_mulVec, hv, neg_add_cancel]⟩
    rw [det_add_one_fin_two _ hdet] at h3
    have h4 : (A ^ k).trace = -2 := by linarith
    rw [h4] at h2
    simp at h2

end Matrix

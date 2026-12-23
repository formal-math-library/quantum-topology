import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Roots and degrees of the rescaled Chebyshev polynomials of the second kind

For every integer `k` we give the derivative of `S k`, the values at `1` and `-1` up to vanishing,
and the leading terms.
-/

open Polynomial Polynomial.Chebyshev

namespace Polynomial.Chebyshev

variable {R : Type*} [CommRing R]

theorem X_sq_sub_four_mul_derivative_S (k : ℤ) :
    (X ^ 2 - 4) * derivative (S R k) = (k : R[X]) * X * S R k -
      2 * (k + 1 : R[X]) * S R (k - 1) := by
  induction k using Chebyshev.induct with
  | zero => simp
  | one => simp; ring
  | add_two n ih1 ih2 =>
    have h := congr_arg derivative (Chebyshev.S_add_two R (n : ℤ))
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul] at h
    have h₀ := Chebyshev.S_sub_one R (n : ℤ)
    rw [show ((n : ℤ) + 1 - 1) = n by ring] at ih1
    rw [show ((n : ℤ) + 2 - 1) = n + 1 by ring]
    push_cast at ih1 ih2 ⊢
    rw [Chebyshev.S_add_two R (n : ℤ)]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul]
    linear_combination (X : R[X]) * ih1 - ih2 + 2 * ((n : R[X]) + 1) * h₀
  | neg_add_one n ih1 ih2 =>
    rw [show (-(n : ℤ) + 1 - 1) = -n by ring] at ih2
    have h₀ := Chebyshev.S_sub_one R (-(n : ℤ))
    have h₂ := Chebyshev.S_sub_one R (-(n : ℤ) - 1)
    rw [show (-(n : ℤ) - 1 + 1) = -n by ring] at h₂
    push_cast at ih1 ih2 ⊢
    rw [h₂, h₀]
    rw [h₀] at ih1
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul]
    linear_combination (X : R[X]) * ih1 - ih2

/-- A root of `S k`, `k ≠ -1`, is simple. -/
theorem eval_derivative_S_ne_zero {K : Type*} [Field K] [CharZero K] {k : ℤ} (hk : k ≠ -1)
    {y : K} (hy : (S K k).eval y = 0) : (derivative (S K k)).eval y ≠ 0 := by
  intro h
  have hd := congr_arg (eval y) (X_sq_sub_four_mul_derivative_S (R := K) k)
  have hp := congr_arg (eval y) (Chebyshev.S_sq_add_S_sq K (k - 1))
  have hk' : (k : K) + 1 ≠ 0 := by exact_mod_cast fun e => hk (by omega)
  simp only [sub_add_cancel] at hp
  simp [hy, h, hk'] at hd hp
  simp [hd] at hp

/-- At `1` and at `-1` the polynomial `S k` vanishes only for `k ≡ 2` modulo `3`. -/
theorem eval_S_ne_zero_of_sq_eq_one [IsDomain R] {k : ℤ} (hk : k % 3 ≠ 2) {e : R}
    (he : e ^ 2 = 1) : (S R k).eval e ≠ 0 := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have step (j : ℤ) : (S R (j + 3)).eval e = -e * (S R j).eval e := by
    have h₁ : S R (j + 3) = X * S R (j + 2) - S R (j + 1) := by
      simpa [add_assoc] using Chebyshev.S_add_two R (j + 1)
    rw [h₁, Chebyshev.S_add_two R j]
    simp only [eval_sub, eval_mul, eval_X]
    linear_combination (S R (j + 1)).eval e * he
  have base (q r : ℤ) (hr : (S R r).eval e ≠ 0) : (S R (3 * q + r)).eval e ≠ 0 := by
    induction q with
    | zero => simpa using hr
    | succ q ih =>
      rw [show 3 * ((q : ℤ) + 1) + r = 3 * q + r + 3 by ring, step]
      exact mul_ne_zero (neg_ne_zero.2 he0) ih
    | pred q ih =>
      have h := step (3 * (-(q : ℤ) - 1) + r)
      rw [show 3 * (-(q : ℤ) - 1) + r + 3 = 3 * -(q : ℤ) + r by ring] at h
      exact fun e => ih (by rw [h, e, mul_zero])
  have hr : k % 3 = 0 ∨ k % 3 = 1 := by omega
  rw [← Int.mul_ediv_add_emod k 3]
  exact base _ _ (by rcases hr with h | h <;> simp [h, he0])

theorem natDegree_S_natCast_le (m : ℕ) : (S R m).natDegree ≤ m ∧ (S R m).coeff m = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using natDegree_X_le (R := R)
  | more m h0 h1 =>
    have he : S R ((m + 2 : ℕ) : ℤ) = X * S R ((m + 1 : ℕ) : ℤ) - S R (m : ℤ) := by
      push_cast; exact Chebyshev.S_add_two R m
    rw [he]
    refine ⟨(natDegree_sub_le _ _).trans (max_le ?_ (h0.1.trans (by omega))), ?_⟩
    · exact (natDegree_mul_le).trans (by linarith [natDegree_X_le (R := R), h1.1])
    · rw [coeff_sub, show m + 2 = m + 1 + 1 from rfl, coeff_X_mul, h1.2,
        coeff_eq_zero_of_natDegree_lt (h0.1.trans_lt (by omega)), sub_zero]

end Polynomial.Chebyshev

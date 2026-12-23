/-
The constant `η` of the invariant at `p = 5` is no algebraic integer.
-/
import Canon.WRT.Pair
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The constant `η` at `p = 5`

At `A = exp (π i / 5)` the number `η² (1 - η²)` is `1 / 5`, so `η` is no algebraic integer: the
value of the 3-sphere lies outside the ground ring of the integral theory.

## Main results

* `WRT.eta_five_not_isIntegral`
-/

noncomputable section

namespace WRT

/-- At `p = 5` and `A = exp (π i / 5)` the constant `η` is no algebraic integer. -/
theorem eta_five_not_isIntegral {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ¬ IsIntegral ℤ (eta 5 A) := by
  intro h
  set a := (A : ℂ) ^ 2 with ha
  have ha5 : a ^ 5 = 1 := by
    rw [ha, ← pow_mul, hA, ← Complex.exp_nat_mul,
      show ((2 * 5 : ℕ) : ℂ) * (Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have ha1 : a ≠ 1 := by
    rw [ha, hA, ← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h2 : ((5 * n : ℤ) : ℂ) * (Real.pi * Complex.I) = ((1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast at hn ⊢
      linear_combination (-5 / 2 : ℂ) * hn
    have h3 : ((5 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) h2
    have := Int.cast_injective h3
    omega
  have hphi : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 ha1) (by linear_combination ha5)
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = a ^ 4 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, ← ha]
    exact inv_eq_of_mul_eq_one_right (by linear_combination ha5)
  have hs : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden : (Complex.I * ((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 = -5 := by
    rw [mul_pow, Complex.I_sq, hs]; ring
  have hη : eta 5 A ^ 2 = -(a - a ^ 4) ^ 2 / 5 := by
    rw [eta, hinv, ← ha, div_pow, Nat.cast_ofNat, hden]
    ring
  have hu : (a - a ^ 4) ^ 2 = a ^ 2 - 2 + a ^ 3 := by
    linear_combination (a ^ 3 - 2) * ha5
  have hrel : eta 5 A ^ 2 * (1 - eta 5 A ^ 2) = algebraMap ℚ ℂ (1 / 5) := by
    rw [hη, hu]
    simp only [one_div, map_inv₀, map_ofNat]
    linear_combination (-(1 : ℂ) / 25) * hphi - ((2 + a) / 25) * ha5
  have hint := (h.pow 2).mul (isIntegral_one.sub (h.pow 2))
  rw [hrel, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h5 : ((5 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [show (y : ℚ) = algebraMap ℤ ℚ y from rfl, hy]
    norm_num
  have := Int.cast_injective h5
  omega

end WRT

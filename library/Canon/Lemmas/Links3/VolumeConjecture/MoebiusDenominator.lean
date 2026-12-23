/-
The denominator of the image of a rational number under a Möbius transformation.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The denominator of a Möbius image

For a matrix `γ = (a b; c d)` in `SL(2, ℤ)` the denominator of `(a x + b) / (c x + d)` is
`|c x + d|` times that of `x`.

## Main results

* `Published3.moebius_den`: the denominator of the image.
* `Published3.moebius_den_rpow`: the quotient of the powers `3 / 2` of the two denominators.
-/

open scoped MatrixGroups

namespace Published3

/-- The denominator of a quotient of coprime integers. -/
theorem den_div_of_isCoprime {m n : ℤ} (hn : n ≠ 0) (h : IsCoprime m n) :
    (((m : ℚ) / n).den : ℤ) = |n| := by
  rcases lt_or_gt_of_ne hn with h0 | h0
  · have h1 : ((m : ℚ) / n) = ((-m : ℤ) : ℚ) / ((-n : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
    rw [h1, abs_of_neg h0, Rat.den_div_eq_of_coprime (by omega)]
    exact Int.isCoprime_iff_gcd_eq_one.1 (h.neg_neg)
  · rw [abs_of_pos h0, Rat.den_div_eq_of_coprime h0]
    exact Int.isCoprime_iff_gcd_eq_one.1 h

/-- The denominator of `γ x` is `|c x + d|` times the denominator of `x`. -/
theorem moebius_den (γ : SL(2, ℤ)) (x : ℚ) (h : (γ 1 0 : ℚ) * x + γ 1 1 ≠ 0) :
    ((((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)).den : ℚ) =
      |(γ 1 0 : ℚ) * x + γ 1 1| * x.den := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  have hn : ((γ 1 0 * x.num + γ 1 1 * x.den : ℤ) : ℚ) = ((γ 1 0 : ℚ) * x + γ 1 1) * x.den := by
    push_cast
    linear_combination -(γ 1 0 : ℚ) * hx
  have hm : ((γ 0 0 * x.num + γ 0 1 * x.den : ℤ) : ℚ) = ((γ 0 0 : ℚ) * x + γ 0 1) * x.den := by
    push_cast
    linear_combination -(γ 0 0 : ℚ) * hx
  have hne : γ 1 0 * x.num + γ 1 1 * x.den ≠ 0 := by
    intro h0
    rw [h0] at hn
    exact (mul_ne_zero h hq) (by exact_mod_cast hn.symm)
  have hcop : IsCoprime (γ 0 0 * x.num + γ 0 1 * x.den) (γ 1 0 * x.num + γ 1 1 * x.den) := by
    obtain ⟨u, v, huv⟩ := x.isCoprime_num_den
    refine ⟨u * γ 1 1 - v * γ 1 0, v * γ 0 0 - u * γ 0 1, ?_⟩
    linear_combination huv + (u * x.num + v * x.den) * hdet
  have := den_div_of_isCoprime hne hcop
  rw [hm, hn, mul_div_mul_right _ _ hq] at this
  have h2 := congrArg (fun k : ℤ => (k : ℚ)) this
  simp only [Int.cast_natCast, Int.cast_abs, hn, abs_mul, Nat.abs_cast] at h2
  exact h2

/-- The quotient of the powers `3 / 2` of the denominators of `γ x` and `x`, divided by the same
power of `(x + d / c) / i`, does not depend on `x`. -/
theorem moebius_den_rpow (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) {x : ℚ} (hx : 0 < x + γ 1 1 / γ 1 0) :
    ((((((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)).den : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) /
        (((x.den : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) /
        ((((x + γ 1 1 / γ 1 0 : ℚ) : ℝ) : ℂ) * -Complex.I) ^ (3 / 2 : ℂ) =
      ((|(γ 1 0 : ℝ)| ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (-Complex.I) ^ (3 / 2 : ℂ) := by
  have hc' : (γ 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have h1 : (γ 1 0 : ℚ) * x + γ 1 1 = γ 1 0 * (x + γ 1 1 / γ 1 0) := by
    rw [mul_add, mul_div_cancel₀ _ hc']
  have h2 := moebius_den γ x (by rw [h1]; exact mul_ne_zero hc' hx.ne')
  generalize (x + γ 1 1 / γ 1 0 : ℚ) = y at *
  rw [h1, abs_mul, abs_of_pos hx] at h2
  have hx' : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hx
  have h3 : ((((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)).den : ℝ) =
      |(γ 1 0 : ℝ)| * y * x.den := by
    rw [h1]
    exact_mod_cast congrArg (fun t : ℚ => (t : ℝ)) h2
  have h4 : (((y : ℝ) : ℂ) * -Complex.I) ^ (3 / 2 : ℂ) =
      (((y : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (-Complex.I) ^ (3 / 2 : ℂ) := by
    have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
    have hd : ((y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hd hI), Complex.log_ofReal_mul hx' hI, add_mul,
      Complex.exp_add, Complex.cpow_def_of_ne_zero hI, Complex.ofReal_cpow hx'.le,
      Complex.cpow_def_of_ne_zero hd, Complex.ofReal_log hx'.le]
    push_cast
    rfl
  have hq : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  rw [h4, h3, Real.mul_rpow (by positivity) hq.le, Real.mul_rpow (abs_nonneg _) hx'.le]
  have e1 : (((x.den : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'
  have e2 : (((y : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hx' _).ne'
  push_cast at e1 e2 ⊢
  field_simp

end Published3

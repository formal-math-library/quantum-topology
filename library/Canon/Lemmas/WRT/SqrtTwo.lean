/-
Rational combinations of `1` and `√2` in the complex numbers.
-/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Basic

/-!
# Rational combinations of `1` and `√2`

The number `√2` is irrational, so the complex numbers `1` and `√2` are linearly independent
over the rational numbers: a combination `p + q √2` with rational `p` and `q` vanishes only
for `p = q = 0`.
-/

namespace Complex

/-- A combination `p + q √2` of `1` and `√2` with rational coefficients is the complex number
`0` only for `p = q = 0`. -/
theorem ratCast_add_mul_sqrt_two_eq_zero {p q : ℚ} (h : (p : ℂ) + q * (√2 : ℝ) = 0) :
    p = 0 ∧ q = 0 := by
  have hr : (p : ℝ) + q * √2 = 0 := by exact_mod_cast h
  have hq : q = 0 := by
    by_contra hq
    refine irrational_sqrt_two.ne_rat (-p / q) ?_
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linarith
  refine ⟨?_, hq⟩
  rw [hq] at hr
  simpa using hr

/-- A combination `p + q √2` of `1` and `√2` with integer coefficients is the complex number
`0` only for `p = q = 0`. -/
theorem intCast_add_mul_sqrt_two_eq_zero {p q : ℤ} (h : (p : ℂ) + q * (√2 : ℝ) = 0) :
    p = 0 ∧ q = 0 := by
  have h' := ratCast_add_mul_sqrt_two_eq_zero (p := p) (q := q) (by push_cast; exact h)
  exact_mod_cast h'

end Complex

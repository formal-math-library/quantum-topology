import Canon.Other.Proofs.KnotPolynomial.HExpansion

/-!
# The exponential substitution

The units `exp (c * h)` multiply by adding the constants `c`, and the substitutions
`T ↦ exp (c * h)` for different `c` are rescalings of one another.

## Main results

* `Canon.KnotPolynomial.expUnit_zpow`: `exp (c * h) ^ m = exp (c * m * h)`.
* `Canon.KnotPolynomial.rescale_expSubst`: rescaling `h` rescales `c`.
-/

noncomputable section

open PowerSeries LaurentPolynomial

namespace Canon.KnotPolynomial

/-- The exponentials multiply by adding the constants. -/
theorem expUnit_mul (a b : ℚ) : expUnit a * expUnit b = expUnit (a + b) :=
  Units.ext (exp_mul_exp_eq_exp_add a b)

/-- At `c = 0` the exponential is one. -/
theorem expUnit_zero : expUnit 0 = 1 :=
  Units.ext (by simp [expUnit])

/-- An integer power of `exp (c * h)` is `exp (c * m * h)`. -/
theorem expUnit_zpow (c : ℚ) (m : ℤ) : expUnit c ^ m = expUnit (c * m) := by
  induction m using Int.induction_on with
  | zero => simp [expUnit_zero]
  | succ m ih => rw [zpow_add_one, ih, expUnit_mul]; congr 1; push_cast; ring
  | pred m ih =>
    rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul, expUnit_mul]
    congr 1; push_cast; ring

/-- Rescaling the variable by `a` takes `exp (c * h)` to `exp (c * a * h)`. -/
theorem rescale_expUnit (a c : ℚ) :
    rescale a (expUnit c : ℚ⟦X⟧) = (expUnit (c * a) : ℚ⟦X⟧) :=
  rescale_rescale _ _ _

/-- The coefficient of `h ^ n` of `exp (c * h)` is `c ^ n / n!`. -/
theorem coeff_expUnit (c : ℚ) (n : ℕ) :
    coeff n (expUnit c : ℚ⟦X⟧) = c ^ n / (n.factorial : ℚ) := by
  simp [expUnit, coeff_rescale, coeff_exp, div_eq_mul_inv]

/-- The constant term of `exp (c * h)` is one. -/
@[simp] theorem constantCoeff_expUnit (c : ℚ) : constantCoeff (expUnit c : ℚ⟦X⟧) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_expUnit]

/-- A power of the variable is sent to the exponential of a multiple of `c`. -/
theorem expSubst_T (c : ℚ) (m : ℤ) : expSubst c (T m) = (expUnit (c * m) : ℚ⟦X⟧) := by
  rw [expSubst, eval₂_T, expUnit_zpow]

/-- Rescaling the series of a Laurent polynomial rescales the constant of the substitution. -/
theorem rescale_expSubst (a c : ℚ) (p : ℤ[T;T⁻¹]) :
    rescale a (expSubst c p) = expSubst (c * a) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n b =>
    simp only [map_mul, expSubst_T, rescale_expUnit, mul_right_comm c]
    congr 1
    simp

/-- A substitution `T ↦ T ^ k` before `T ↦ exp (c * h)` multiplies `c` by `k`. -/
theorem expSubst_comp_eq (φ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) (k : ℤ) (hφ : ∀ m, φ (T m) = T (k * m))
    (c : ℚ) (p : ℤ[T;T⁻¹]) : expSubst c (φ p) = expSubst (c * k) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n b =>
    simp only [eq_intCast, map_mul, map_intCast, hφ, expSubst_T, Int.cast_mul, ← mul_assoc]

end Canon.KnotPolynomial

end

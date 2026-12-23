import Mathlib.Data.Complex.Basic

namespace Canon.Models.SignCharacterComplex

/-- The homomorphism `χ ↦ (-1)^χ` from `ℤ` to the additive copy of `ℂ^×`. -/
noncomputable def signChar : ℤ →+ Additive ℂˣ :=
  zmultiplesHom (Additive ℂˣ) (Additive.ofMul (-1))

/-- The value of `signChar` at `χ` is `(-1)^χ`. -/
theorem signChar_apply (χ : ℤ) : signChar χ = Additive.ofMul ((-1 : ℂˣ) ^ χ) := by
  simp [signChar, ofMul_zpow]

/-- `signChar` is even: `(-1)^(-χ) = (-1)^χ`. -/
theorem signChar_neg (χ : ℤ) : signChar (-χ) = signChar χ := by
  rw [signChar_apply, signChar_apply, zpow_neg, ← inv_zpow, inv_neg_one]

/-- `signChar` is not trivial: `(-1)^1 ≠ 1` in `ℂ^×`. -/
theorem signChar_one_ne_zero : signChar 1 ≠ 0 := by
  rw [signChar_apply, zpow_one, ← ofMul_one, Ne, Additive.ofMul.apply_eq_iff_eq]
  intro h
  have h' : ((-1 : ℂˣ) : ℂ) = 1 := by rw [h]; rfl
  rw [Units.val_neg, Units.val_one] at h'
  exact two_ne_zero (one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp h'))

/-- Twice `signChar` is trivial: `((-1)^χ)^2 = 1`. -/
theorem signChar_add_self (χ : ℤ) : signChar χ + signChar χ = 0 := by
  calc signChar χ + signChar χ = signChar (-χ) + signChar χ := by rw [signChar_neg]
    _ = 0 := by rw [← map_add, neg_add_cancel, map_zero]

end Canon.Models.SignCharacterComplex

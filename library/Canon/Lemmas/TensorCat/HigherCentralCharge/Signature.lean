import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.TensorCat.WittSignature
import Canon.TensorCat.DimensionSignature

/-!
# The dimension signature through an automorphism of the complex numbers

An automorphism of the field of algebraic numbers extends to one of `ℂ`; through such an
extension the signature of a fusion category is the quotient of the image of the square root of
the global dimension by the square root of the image of the global dimension.

* `TensorCat.coe_algebraicSignature_sqrt_eq`: the signature of the square root of a totally
  positive number;
* `TensorCat.coe_dimensionSignature_eq`: the signature of a fusion category.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {σ : Gal(algebraicClosure ℚ ℂ/ℚ)} {σ' : ℂ ≃+* ℂ}

/-- The signature of the positive square root of a totally positive number `x` is the quotient
`σ √x / √(σ x)`, read through an extension of `σ` to `ℂ`. -/
theorem coe_algebraicSignature_sqrt_eq (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) {x : ℂ}
    (hx : IsTotallyPositiveB x) :
    ((algebraicSignature σ (Real.sqrt x.re : ℂ) : ℤ) : ℂ) =
      σ' (Real.sqrt x.re : ℂ) / (Real.sqrt (σ' x).re : ℂ) := by
  rw [ringEquiv_sqrt_div_sqrt_eq_sign hx σ']
  have hmem : (Real.sqrt x.re : ℂ) ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_sqrt_re_of_isTotallyPositiveB hx)
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_ringEquiv_sqrt_eq hx σ'
  have hval : ((σ ⟨_, hmem⟩ : algebraicClosure ℚ ℂ) : ℂ) = s := (hσ ⟨_, hmem⟩).symm.trans hs
  rw [hs, Complex.ofReal_re, algebraicSignature]
  rcases lt_or_gt_of_ne hs0 with hlt | hlt
  · rw [if_pos ⟨hmem, by rw [hval, Complex.ofReal_re]; exact hlt⟩, sign_neg hlt]
    simp
  · rw [if_neg, sign_pos hlt]
    · simp
    · rintro ⟨_, h⟩
      rw [hval, Complex.ofReal_re] at h
      exact lt_asymm hlt h

/-- The dimension signature of a fusion category, read through an extension of `σ` to `ℂ`. -/
theorem coe_dimensionSignature_eq (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] :
    ((dimensionSignature σ C : ℤ) : ℂ) =
      σ' (Real.sqrt (globalDim ℂ C).re : ℂ) / (Real.sqrt (σ' (globalDim ℂ C)).re : ℂ) :=
  coe_algebraicSignature_sqrt_eq hσ (isTotallyPositive_globalDim ℂ C)

/-- The dimension signature of a fusion category is the sign of the image of the square root of
the global dimension under an extension of `σ` to `ℂ`. -/
theorem coe_dimensionSignature_eq_sign (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] :
    ((dimensionSignature σ C : ℤ) : ℂ) =
      ((SignType.sign (σ' (Real.sqrt (globalDim ℂ C).re : ℂ)).re : SignType) : ℂ) :=
  (coe_dimensionSignature_eq hσ C).trans
    (ringEquiv_sqrt_div_sqrt_eq_sign (isTotallyPositive_globalDim ℂ C) σ')

end TensorCat

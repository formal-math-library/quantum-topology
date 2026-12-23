import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.Sixteen.ProductExists
import Canon.Lemmas.ModularExtension.Sixteen.ProductInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ProductTransport
import Canon.Lemmas.ModularExtension.Sixteen.StandardClass
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.ModularExtension.Sixteen.TypeInvariant

/-!
# Laws of the product of modular extensions of super vector spaces

The relation `TensorCat.IsProductOverSVec E₁ E₂ E₃` says that `E₃` is a product over `sVec` of
the modular extensions `E₁` and `E₂` of `sVec`.  The braiding invariant of a product is the
product of the invariants, products exist, and the invariant determines the class of a modular
extension of `sVec`.  Hence the relation is the multiplication of the invariants
(`TensorCat.Sixteen.isProductOverSVec_iff_of_isInvariant`): on the sixteen standard extensions
it is the multiplication table of the sixteenth roots of unity
(`TensorCat.Sixteen.isProductOverSVec_std_iff`).  The laws of an abelian group follow for the
relation itself: it is single valued on classes, commutative and associative, the extensions of
invariant `1` are its units, and every extension has an inverse.  It is not symmetric in its
first and third arguments.
-/

namespace TensorCat

open CategoryTheory

namespace Sixteen

variable {E₁ E₂ E₃ : ModularExtension SVec.1}

/-- Two modular extensions of `sVec` with the same braiding invariant have the same class in
`Mext(sVec)`. -/
theorem mk_eq_mk_of_isInvariant {ξ : ℂ} (h₁ : IsInvariant E₁.ι ξ) (h₂ : IsInvariant E₂.ι ξ) :
    Mext.mk E₁ = Mext.mk E₂ :=
  (E₁.isMinimalExtension.hasType h₁).mk_eq_mk (E₂.isMinimalExtension.hasType h₂)

/-- Modular extensions of `sVec` with the same class in `Mext(sVec)` have the same braiding
invariants. -/
theorem IsInvariant.of_mk_eq {ξ : ℂ} (h : Mext.mk E₁ = Mext.mk E₂) (h₁ : IsInvariant E₁.ι ξ) :
    IsInvariant E₂.ι ξ :=
  h₁.of_isEquivalentExtension (ModularExtension.isEquivalentExtension_of_mk_eq h)

/-- **The product over `sVec` is the multiplication of the braiding invariants**: for modular
extensions `E₁`, `E₂`, `E₃` of `sVec` with invariants `ξ₁`, `ξ₂`, `ξ₃`, the extension `E₃` is a
product of `E₁` and `E₂` over `sVec` exactly when `ξ₃ = ξ₁ ξ₂`. -/
theorem isProductOverSVec_iff_of_isInvariant {ξ₁ ξ₂ ξ₃ : ℂ} (h₁ : IsInvariant E₁.ι ξ₁)
    (h₂ : IsInvariant E₂.ι ξ₂) (h₃ : IsInvariant E₃.ι ξ₃) :
    IsProductOverSVec E₁ E₂ E₃ ↔ ξ₃ = ξ₁ * ξ₂ := by
  constructor
  · intro h
    exact E₃.isMinimalExtension.isInvariant_unique h₃
      (isInvariant_mul_of_isProductOverSVec h h₁ h₂)
  · intro hξ
    obtain ⟨E, hE⟩ := exists_isProductOverSVec E₁ E₂
    have hE₃ := isInvariant_mul_of_isProductOverSVec hE h₁ h₂
    rw [← hξ] at hE₃
    exact isProductOverSVec_iff_isDiagonalCondensation_fermion.2
      ((isProductOverSVec_iff_isDiagonalCondensation_fermion.1 hE).of_isEquivalentExtension
        (ModularExtension.isEquivalentExtension_of_mk_eq (mk_eq_mk_of_isInvariant h₃ hE₃)))

/-- **The multiplication table of the sixteen standard modular extensions of `sVec`**: the
standard extension of `ξ₃` is a product over `sVec` of those of `ξ₁` and `ξ₂` exactly when
`ξ₃ = ξ₁ ξ₂`. -/
theorem isProductOverSVec_std_iff (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) :
    IsProductOverSVec (std ξ₁) (std ξ₂) (std ξ₃) ↔ ξ₃.1 = ξ₁.1 * ξ₂.1 :=
  isProductOverSVec_iff_of_isInvariant (hasType_std ξ₁).isInvariant (hasType_std ξ₂).isInvariant
    (hasType_std ξ₃).isInvariant

end Sixteen

namespace IsProductOverSVec

open Sixteen

variable {E₁ E₂ E₃ E₁' E₂' E₃' : ModularExtension SVec.1}

/-- **The product over `sVec` is well defined on classes**: products of modular extensions of
`sVec` with the same classes in `Mext(sVec)` have the same class. -/
theorem mk_eq_mk (h : IsProductOverSVec E₁ E₂ E₃) (h' : IsProductOverSVec E₁' E₂' E₃')
    (h₁ : Mext.mk E₁ = Mext.mk E₁') (h₂ : Mext.mk E₂ = Mext.mk E₂') :
    Mext.mk E₃ = Mext.mk E₃' := by
  obtain ⟨ξ₁, hξ₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, hξ₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  exact mk_eq_mk_of_isInvariant (isInvariant_mul_of_isProductOverSVec h hξ₁ hξ₂)
    (isInvariant_mul_of_isProductOverSVec h' (hξ₁.of_mk_eq h₁) (hξ₂.of_mk_eq h₂))

/-- **The product over `sVec` is commutative**: a product of `E₁` and `E₂` is a product of
`E₂` and `E₁`. -/
theorem comm (h : IsProductOverSVec E₁ E₂ E₃) : IsProductOverSVec E₂ E₁ E₃ := by
  obtain ⟨ξ₁, hξ₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, hξ₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₃, hξ₃⟩ := E₃.isMinimalExtension.exists_isInvariant
  rw [isProductOverSVec_iff_of_isInvariant hξ₂ hξ₁ hξ₃, mul_comm]
  exact (isProductOverSVec_iff_of_isInvariant hξ₁ hξ₂ hξ₃).1 h

/-- **The product over `sVec` is associative**: if `E₁₂` is a product of `E₁` and `E₂`, and
`E₂₃` one of `E₂` and `E₃`, then a product of `E₁₂` and `E₃` is a product of `E₁` and `E₂₃`. -/
theorem assoc {E₁₂ E₂₃ E : ModularExtension SVec.1} (h₁₂ : IsProductOverSVec E₁ E₂ E₁₂)
    (h₂₃ : IsProductOverSVec E₂ E₃ E₂₃) (h : IsProductOverSVec E₁₂ E₃ E) :
    IsProductOverSVec E₁ E₂₃ E := by
  obtain ⟨ξ₁, hξ₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, hξ₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₃, hξ₃⟩ := E₃.isMinimalExtension.exists_isInvariant
  have h' := isInvariant_mul_of_isProductOverSVec h
    (isInvariant_mul_of_isProductOverSVec h₁₂ hξ₁ hξ₂) hξ₃
  rw [isProductOverSVec_iff_of_isInvariant hξ₁
    (isInvariant_mul_of_isProductOverSVec h₂₃ hξ₂ hξ₃) h', mul_assoc]

/-- **Units of the product over `sVec`**: a modular extension `E₁` of `sVec` is a product of
itself and any modular extension of braiding invariant `1`. -/
theorem of_isInvariant_one (E₁ : ModularExtension SVec.1) (h₂ : IsInvariant E₂.ι 1) :
    IsProductOverSVec E₁ E₂ E₁ := by
  obtain ⟨ξ₁, hξ₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  rw [isProductOverSVec_iff_of_isInvariant hξ₁ h₂ hξ₁, mul_one]

/-- A modular extension of `sVec` that is a product of itself with itself has braiding
invariant `1`. -/
theorem isInvariant_one_of_self {E : ModularExtension SVec.1} (h : IsProductOverSVec E E E) :
    IsInvariant E.ι 1 := by
  obtain ⟨ξ, hξ⟩ := E.isMinimalExtension.exists_isInvariant
  have h1 := (isProductOverSVec_iff_of_isInvariant hξ hξ hξ).1 h
  have h16 := E.isMinimalExtension.pow_sixteen_of_isInvariant hξ
  have h0 : ξ ≠ 0 := by
    rintro rfl
    norm_num at h16
  have h2 : ξ = 1 := by
    have h3 : ξ * (ξ - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 h0
    · linear_combination h4
  rw [← h2]
  exact hξ

/-- **Inverses for the product over `sVec`**: for a modular extension `E` of `sVec` and one,
`U`, of braiding invariant `1`, there is a modular extension `E'` of `sVec` such that `U` is a
product of `E` and `E'`. -/
theorem exists_inverse (E : ModularExtension SVec.1) {U : ModularExtension SVec.1}
    (hU : IsInvariant U.ι 1) : ∃ E' : ModularExtension SVec.1, IsProductOverSVec E E' U := by
  obtain ⟨ξ, hξ⟩ := E.isMinimalExtension.exists_isInvariant
  have h16 := E.isMinimalExtension.pow_sixteen_of_isInvariant hξ
  have h0 : ξ ≠ 0 := by
    rintro rfl
    norm_num at h16
  have h16' : ξ⁻¹ ^ 16 = 1 := by rw [inv_pow, h16, inv_one]
  refine ⟨std ⟨ξ⁻¹, h16'⟩, ?_⟩
  rw [isProductOverSVec_iff_of_isInvariant hξ (hasType_std ⟨ξ⁻¹, h16'⟩).isInvariant hU,
    mul_inv_cancel₀ h0]

/-- **The product over `sVec` is not the division**: there are modular extensions `E₁`, `E₂`,
`E₃` of `sVec` such that `E₃` is a product of `E₁` and `E₂`, while `E₁` is not a product of
`E₃` and `E₂`. -/
theorem exists_not_swap : ∃ E₁ E₂ E₃ : ModularExtension SVec.1,
    IsProductOverSVec E₁ E₂ E₃ ∧ ¬ IsProductOverSVec E₃ E₂ E₁ := by
  have hI : Complex.I ^ 16 = 1 := by
    have h : Complex.I ^ 16 = (Complex.I ^ 4) ^ 4 := by ring
    rw [h, Complex.I_pow_four, one_pow]
  have hI' : (Complex.I * Complex.I) ^ 16 = 1 := by rw [mul_pow, hI, one_mul]
  refine ⟨std ⟨Complex.I, hI⟩, std ⟨Complex.I, hI⟩, std ⟨Complex.I * Complex.I, hI'⟩,
    (isProductOverSVec_std_iff _ _ _).2 rfl, fun h => ?_⟩
  have key : Complex.I = Complex.I * Complex.I * Complex.I := (isProductOverSVec_std_iff _ _ _).1 h
  rw [Complex.I_mul_I] at key
  have h0 : Complex.I = 0 := by linear_combination key / 2
  exact Complex.I_ne_zero h0

end IsProductOverSVec

end TensorCat

import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural

/-!
# The exchange at composites behind two factors

The square of an exchange of two factors at a composite behind them is pasted from its squares at
the two parts, along the comparisons of composites tensored twice on the left.

## Main results

* `swapHeadNat_symm_paste`: transposed squares of exchanges paste along composites.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two factors in front of a composite. -/
abbrev compTensorLeftTwice (x y : M) {p q r : M} (h : p ⟶ q) (h' : q ⟶ r) :
    tensorHom (𝟙 x) (tensorHom (𝟙 y) h) ≫ tensorHom (𝟙 x) (tensorHom (𝟙 y) h') ≅
      tensorHom (𝟙 x) (tensorHom (𝟙 y) (h ≫ h')) :=
  compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (compTensorLeft y h h')

/-- The transposed squares of an exchange paste along composites. -/
theorem swapHeadNat_symm_paste (x y : M) {p q r : M} (h : p ⟶ q) (h' : q ⟶ r) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) h))
        (swapHeadNat (𝟙 x) (𝟙 y) h).symm (swapHeadNat (𝟙 x) (𝟙 y) h').symm)
      (swapHeadNat (𝟙 x) (𝟙 y) (h ≫ h')).symm
      (compTensorLeftTwice x y h h') (compTensorLeftTwice y x h h') := by
  have h₀ := swapHeadNat_natural (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom (𝟙 (h ≫ h'))
  rw [swapHeadNat_comp] at h₀
  have k := (BicatSquare.isNatural_changeSides _ _ _).trans h₀
  have e : ∀ (x y : M), (tensorComp (𝟙 x) (tensorHom (𝟙 y) h) (𝟙 x) (tensorHom (𝟙 y) h') ≪≫
        tensorIso (Iso.refl _) (tensorComp (𝟙 y) h (𝟙 y) h')).hom ≫
      tensorHom₂ (λ_ (𝟙 x)).hom (tensorHom₂ (λ_ (𝟙 y)).hom (𝟙 (h ≫ h'))) =
      (compTensorLeftTwice x y h h').hom := by
    intro x y
    simp
    erw [← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
  rw [e, e] at k
  simp only [BicatSquare.IsNatural] at k
  simp only [BicatSquare.IsCompatible, Iso.symm_hom]
  have hp : (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) h))
      (swapHeadNat (𝟙 x) (𝟙 y) h).symm (swapHeadNat (𝟙 x) (𝟙 y) h').symm).hom =
      (BicatSquare.comp (swapHeadNat (𝟙 x) (𝟙 y) h) (swapHeadNat (𝟙 x) (𝟙 y) h')).inv := by
    simp
  rw [hp, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact k.symm

end Canon.SymmetricMonoidalBicategoryData

import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Pull

/-!
# An exchange followed by a braiding with the rest

The cells which replace an exchange followed by the braiding of one of the exchanged factors with
the rest by pushing that factor to the right end are natural in the three factors, and two of them
compose to the involution of the exchange.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')

/-- The square of pushing a letter behind another to the right end. -/
abbrev tailBraidingNat : BicatSquare (tensorHom (𝟙 b) (braiding a c) ≫ (associator b c a).inv)
      (tensorHom (𝟙 b') (braiding a' c') ≫ (associator b' c' a').inv)
      (tensorHom g (tensorHom f h)) (tensorHom (tensorHom g h) f) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))
    (associatorInvNat g h f)

/-- The cell of the hexagon between exchanges is natural in the three factors. -/
theorem hexagonExchange_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat f g h)
        (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h)))
      (BicatSquare.paste (braidingNat f (tensorHom g h)) (associatorNat g h f))
      (hexagonExchange a b c) (hexagonExchange a' b' c') := by
  let T := BicatSquare.tensor (braidingNat f g) (BicatSquare.id h)
  let X := BicatSquare.tensor (BicatSquare.id g) (braidingNat f h)
  have k₁ := (BicatSquare.isCompatible_paste_assoc T (associatorNat g f h) X).trans
    (isModification.hexagonatorForward_natural f g h).symm
  have k₂ := (BicatSquare.isCompatible_paste_assoc (associatorInvNat f g h)
      (BicatSquare.paste T (associatorNat g f h)) X).trans
    (((BicatSquare.isCompatible_refl (associatorInvNat f g h)).paste k₁).trans
      ((BicatSquare.isCompatible_paste_assoc (associatorInvNat f g h) (associatorNat f g h)
          (BicatSquare.paste (braidingNat f (tensorHom g h)) (associatorNat g h f))).symm.trans
        (((BicatSquare.isCompatible_mate_paste (associatorNat f g h)).paste
            (BicatSquare.isCompatible_refl _)).trans (BicatSquare.isCompatible_id_paste _))))
  simp only [swapHeadNat]
  convert k₂ using 1 <;> ext <;> simp [hexagonExchange]

/-- Pushing the first of two exchanged factors to the right end is natural. -/
theorem swapHeadToEnd_natural :
    BicatSquare.IsCompatible (BicatSquare.paste (swapHeadNat f g h) (tailBraidingNat f g h))
      (braidingNat f (tensorHom g h)) (swapHeadToEnd a b c) (swapHeadToEnd a' b' c') := by
  have k := (BicatSquare.isCompatible_paste_assoc (swapHeadNat f g h)
      (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h)) (associatorInvNat g h f)).symm.trans
    (((hexagonExchange_natural f g h).paste
        (BicatSquare.isCompatible_refl (associatorInvNat g h f))).trans
      ((BicatSquare.isCompatible_paste_assoc (braidingNat f (tensorHom g h))
          (associatorNat g h f) (associatorInvNat g h f)).trans
        (((BicatSquare.isCompatible_refl (braidingNat f (tensorHom g h))).paste
            (BicatSquare.isCompatible_paste_mate (associatorNat g h f))).trans
          (BicatSquare.isCompatible_paste_id _))))
  convert k using 1 <;> ext <;> simp [swapHeadToEnd]

/-- Pushing the second of two exchanged factors to the right end is natural. -/
theorem swapHeadSndToEnd_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat f g h) (braidingNat g (tensorHom f h)))
      (tailBraidingNat g f h) (swapHeadSndToEnd a b c) (swapHeadSndToEnd a' b' c') := by
  have k := ((BicatSquare.isCompatible_refl (swapHeadNat f g h)).paste
      (swapHeadToEnd_natural g f h).symm).trans
    ((BicatSquare.isCompatible_paste_assoc (swapHeadNat f g h) (swapHeadNat g f h)
        (tailBraidingNat g f h)).symm.trans
      (((swapHeadInvolution_natural f g h).paste
          (BicatSquare.isCompatible_refl (tailBraidingNat g f h))).trans
        (BicatSquare.isCompatible_id_paste _)))
  convert k using 1 <;> ext <;> simp [swapHeadSndToEnd]

variable (a b c)

/-- Pushing to the right end through two opposite exchanges, starting from the first factor, is
the involution. -/
theorem swapHeadSndToEnd_toEnd :
    (α_ (swapHead a b c) (swapHead b a c) (braiding a (tensorObj b c))).hom ≫
        swapHead a b c ◁ (swapHeadSndToEnd b a c).hom ≫ (swapHeadToEnd a b c).hom =
      (swapHeadInvolution a b c).hom ▷ braiding a (tensorObj b c) ≫ (λ_ _).hom := by
  have z := isZigzag_swapHeadInvolution a b c
  simp only [IsZigzag] at z
  simp only [swapHeadSndToEnd, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (swapHead a b c ≫ swapHead b a c) ◁ (swapHeadToEnd a b c).inv ⊗≫
          ((α_ (swapHead a b c) (swapHead b a c) (swapHead a b c)).hom ≫
            swapHead a b c ◁ (swapHeadInvolution b a c).hom ≫ (ρ_ (swapHead a b c)).hom) ▷
            (tensorHom (𝟙 b) (braiding a c) ≫ (associator b c a).inv) ⊗≫
          (swapHeadToEnd a b c).hom := by bicategory
    _ = 𝟙 _ ⊗≫ ((swapHead a b c ≫ swapHead b a c) ◁ (swapHeadToEnd a b c).inv ≫
          (swapHeadInvolution a b c).hom ▷
            (swapHead a b c ≫ tensorHom (𝟙 b) (braiding a c) ≫ (associator b c a).inv)) ⊗≫
          (swapHeadToEnd a b c).hom := by rw [← z]; bicategory
    _ = 𝟙 _ ⊗≫ (swapHeadInvolution a b c).hom ▷ braiding a (tensorObj b c) ⊗≫
          ((swapHeadToEnd a b c).inv ≫ (swapHeadToEnd a b c).hom) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Pushing to the right end through two opposite exchanges, starting from the second factor, is
the involution. -/
theorem toEnd_swapHeadSndToEnd :
    (α_ (swapHead a b c) (swapHead b a c)
        (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv)).hom ≫
        swapHead a b c ◁ (swapHeadToEnd b a c).hom ≫ (swapHeadSndToEnd a b c).hom =
      (swapHeadInvolution a b c).hom ▷
          (tensorHom (𝟙 a) (braiding b c) ≫ (associator a c b).inv) ≫ (λ_ _).hom := by
  simp only [swapHeadSndToEnd, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

end Canon.SymmetricMonoidalBicategoryData

import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Rotate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidSymmetry
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# The hexagonators as squares of exchanges

The hexagonators as squares from the braidings of products to composites of an exchange and a
braiding, and the naturality of the one from `S`.

## Main definitions

* `hexagonSquare`: the square from `R`.
* `shiftSquare`: the square from `S`.

## Main results

* `swapHeadShift_natural`, `shiftSquare_natural`: it is natural in the three factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The braiding with a product as an exchange and a braiding, from the hexagonator `R`. -/
abbrev hexagonSquare (x a b : M) :
    BicatSquare (braiding x (tensorObj a b)) (swapHead x a b ≫ tensorHom (𝟙 a) (braiding x b))
      (𝟙 (tensorObj x (tensorObj a b))) (associator a b x).hom :=
  λ_ _ ≪≫ hexagonExchange x a b

/-- The braiding of a product with a factor as two exchanges behind the bracketing. -/
abbrev shiftSquare (a b x : M) :
    BicatSquare (braiding (tensorObj a b) x) (tensorHom (𝟙 a) (braiding b x) ≫ swapHead a x b)
      (associator a b x).hom (𝟙 (tensorObj x (tensorObj a b))) :=
  whiskerLeftIso _ (swapHeadShift a b x) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (associator a b x).unit.symm _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm

variable {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')

/-- The two exchanges as one braiding of the product are natural. -/
theorem swapHeadShift_natural :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
        (swapHeadNat f h g))
      (BicatSquare.paste (associatorInvNat f g h) (braidingNat (tensorHom f g) h))
      (swapHeadShift a b c) (swapHeadShift a' b' c') := by
  dsimp only [swapHeadNat, swapHeadShift, hexagonatorShift, bicategoricalIsoComp,
    bicategoricalIso]
  simp only [assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isModification.hexagonatorReverse_natural _ _ _
      | exact isModification.hexagonatorReverse_natural _ _ _
      | exact isCompatible_associator_counit _ _ _
      | apply IsCompatible.trans
      | apply IsCompatible.symm
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
    | exact isCompatible_paste_assoc _ _ _

/-- The square of a product braided past a factor is natural. -/
theorem shiftSquare_natural :
    IsCompatible
      (BicatSquare.paste (associatorNat f g h)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
          (swapHeadNat f h g)))
      (BicatSquare.paste (braidingNat (tensorHom f g) h)
        (BicatSquare.id (tensorHom h (tensorHom f g))))
      (shiftSquare a b c) (shiftSquare a' b' c') :=
  ((swapHeadShift_natural f g h).pasteLeft (associatorNat f g h)).trans
    ((isCompatible_paste_assoc (associatorNat f g h) (associatorInvNat f g h)
      (braidingNat (tensorHom f g) h)).symm.trans
      (((isCompatible_associator_unit f g h).symm.pasteRight _).trans
        ((isCompatible_id_paste _).trans (isCompatible_paste_id _).symm)))

end Canon.SymmetricMonoidalBicategoryData

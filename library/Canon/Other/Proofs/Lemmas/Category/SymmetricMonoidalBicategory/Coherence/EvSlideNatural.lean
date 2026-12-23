import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# Naturality of the slide past a removed pair

The cell by which a factor slides past a removed pair is natural in that factor and in the factor
behind the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b x x' z z' : M}

/-- The exchange with the unit before the left unitor is natural. -/
theorem swapHeadLeftUnitor_natural (f : x ⟶ x') (k : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (swapHeadNat f (𝟙 unit) k) (leftUnitorNat (tensorHom f k)))
      (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat k))
      (swapHeadLeftUnitor x z) (swapHeadLeftUnitor x' z') := by
  dsimp only [swapHeadLeftUnitor, bicategoricalIsoComp, bicategoricalIso,
    WeakInverse.ofEquivalence, WeakInverse.tensorLeft]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, right_iso]
  repeat' with_reducible first
    | apply IsCompatible.pasteLeft
    | apply IsCompatible.pasteRight
    | exact (isCompatible_compTensorLeft _ _ _).symm
    | exact leftUnitorInvSwapHead_natural _ _
    | apply IsCompatible.trans
    | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_id_paste _).symm
    | exact isCompatible_paste_id _
    | exact (isCompatible_tensor_id _ _).symm
    | exact isCompatible_leftUnitor_unit _
    | exact isCompatible_leftUnitor_counit _
    | apply IsCompatible.tensor

/-- The slide of a factor past a removed pair is natural. -/
theorem evHeadSlide_natural (e : tensorObj a b ⟶ unit) (f : x ⟶ x') (k : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (swapHeadNat f (𝟙 a) (tensorHom (𝟙 b) k))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat f (𝟙 b) k))
          (evHeadNat e (tensorHom f k))))
      (BicatSquare.tensor (BicatSquare.id f) (evHeadNat e k))
      (evHeadSlide e x z) (evHeadSlide e x' z') := by
  dsimp only [evHeadSlide, evHeadNat, bicategoricalIsoComp, bicategoricalIso,
    WeakInverse.ofEquivalence, WeakInverse.tensorLeft, comp₃TensorLeft]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact blockExchange_natural _ _ _ _
      | exact swapHeadLeftUnitor_natural _ _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_tensor_id _ _).symm
      | exact (isCompatible_associator_unit _ _ _).symm
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_swapHeadNat_squares _ _ _).symm

end Canon.SymmetricMonoidalBicategoryData

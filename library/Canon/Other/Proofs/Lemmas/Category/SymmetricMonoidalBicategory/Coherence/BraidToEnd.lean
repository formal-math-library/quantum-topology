import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockSlideToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeChart

/-!
# The braid relation followed by pushing its first factor to the right end

Two exchanges of a factor followed by pushing it to the right end make up one braiding with the
product of all other factors. The two sides of the braid relation do so compatibly with the square
of that braiding at the exchange of the other two.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (x a b z : M)

/-- The braid relation as a square between the two pairs of exchanges of its first factor. -/
abbrev braidFace :
    BicatSquare (swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z))
      (swapHead x b (tensorObj a z) ≫ tensorHom (𝟙 b) (swapHead x a z))
      (tensorHom (𝟙 x) (swapHead a b z)) (swapHead a b (tensorObj x z)) :=
  (α_ _ _ _ ≪≫ swapHeadBraid x a b z).symm

/-- The exchange with a pair carries the braid relation to the slide. -/
theorem isCompatible_braidFace :
    BicatSquare.IsCompatible (braidFace x a b z) (blockSlide x a b z).symm
      (blockExchange x a b z) (blockExchange x b a z) := by
  have h : α_ _ _ _ ≪≫ swapHeadBraid x a b z =
      whiskerRightIso (blockExchange x a b z) _ ≪≫ blockSlide x a b z ≪≫
        whiskerLeftIso _ (blockExchange x b a z).symm := by
    ext
    simp [swapHeadBraid_eq]
  simp only [BicatSquare.IsCompatible, braidFace, h]
  generalize blockSlide x a b z = S
  generalize blockExchange x a b z = B
  generalize blockExchange x b a z = B'
  generalize swapHead a b (tensorObj x z) = w at S ⊢
  simp

/-- An exchange behind a factor followed by pushing it to the right end. -/
abbrev liftToEnd :
    tensorHom (𝟙 a) (swapHead x b z) ≫ tensorHom (𝟙 a)
          (tensorHom (𝟙 b) (braiding x z) ≫ (associator b z x).inv) ≫
        (associator a (tensorObj b z) x).inv ≅
      tensorHom (𝟙 a) (braiding x (tensorObj b z)) ≫ (associator a (tensorObj b z) x).inv :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (swapHeadToEnd x b z)) _

/-- Two exchanges of a factor followed by pushing it to the right end. -/
abbrev toEndTwice :
    (swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead x b z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z) ≫ (associator b z x).inv) ≫
        (associator a (tensorObj b z) x).inv ≅
      braiding x (tensorObj a (tensorObj b z)) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (liftToEnd x a b z) ≪≫ swapHeadToEnd x a (tensorObj b z)

/-- Two exchanges of a factor followed by pushing it to the right end, through the hexagonators. -/
theorem toEndTwice_eq :
    toEndTwice x a b z =
      whiskerLeftIso _ (whiskerRightIso
          (compTensorLeft a (tensorHom (𝟙 b) (braiding x z)) (associator b z x).inv).symm _ ≪≫
        α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (twiceExchangeHex x a b z) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (chartTripleInverse a b z x).unit.symm ≪≫ ρ_ _ := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring a
  have hid : ∀ y : M, F.mapId y = tensorId a y := fun y => by
    ext
    exact (congrArg (· ≫ (tensorId a y).hom) (tensor.map₂_id _)).trans (Category.id_comp _)
  have h := map₂_whisker_cancel_last F (hexagonExchange x b z) (associator b z x).unit.symm
  rw [hid] at h
  have hA : compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (swapHeadToEnd x b z) =
      whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (hexagonExchange x b z) ≪≫
          (compTensorLeft a _ _).symm) _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso _ (compTensorLeft a _ _ ≪≫
          tensorIso (Iso.refl _) (associator b z x).unit.symm ≪≫ tensorId a _) ≪≫ ρ_ _ := by
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact h
  have hU : (tensorId a _).symm ≪≫ tensorIso (Iso.refl _) (associator b z x).unit ≪≫
        (compTensorLeft a (associator b z x).hom (associator b z x).inv).symm =
      (compTensorLeft a (associator b z x).hom (associator b z x).inv ≪≫
        tensorIso (Iso.refl _) (associator b z x).unit.symm ≪≫ tensorId a _).symm := by
    ext; simp
  simp only [liftToEnd, hA, toEndTwice, twiceExchangeHex]
  rw [swapHeadToEnd, hU]
  generalize compTensorLeft a (swapHead x b z) (tensorHom (𝟙 b) (braiding x z)) ≪≫ _ = H
  generalize compTensorLeft a (associator b z x).hom (associator b z x).inv ≪≫ _ = U
  generalize compTensorLeft a (tensorHom (𝟙 b) (braiding x z)) (associator b z x).inv = C
  generalize hexagonExchange x a (tensorObj b z) = E
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp,
    BicategoricalCoherence.iso, Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ swapHead x a (tensorObj b z) ◁ tensorHom (𝟙 a) (swapHead x b z) ◁
            C.inv ▷ (associator a (tensorObj b z) x).inv ⊗≫
          swapHead x a (tensorObj b z) ◁ H.hom ▷
            (tensorHom (𝟙 a) (associator b z x).inv ≫ (associator a (tensorObj b z) x).inv) ⊗≫
          ((swapHead x a (tensorObj b z) ≫ tensorHom (𝟙 a) (braiding x (tensorObj b z))) ◁
              (U.hom ▷ (associator a (tensorObj b z) x).inv) ≫
            E.hom ▷ (𝟙 _ ≫ (associator a (tensorObj b z) x).inv)) ⊗≫
          braiding x (tensorObj a (tensorObj b z)) ◁
            (associator a (tensorObj b z) x).unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The braid relation, followed by pushing its first factor to the right end, is compatible with
the square of one braiding. -/
theorem isCompatible_braidFace_chart :
    BicatSquare.IsCompatible
      (BicatSquare.paste (braidFace x a b z)
        (BicatSquare.paste (Iso.symm (swapHeadNat (𝟙 a) (𝟙 b) (braiding x z)) :
            BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
              (tensorHom (𝟙 b) (tensorHom (𝟙 a) (braiding x z))) _ _)
          (swapHeadChart a b z x)))
      (braidingNat (𝟙 x) (swapHead a b z))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (twiceExchangeHex x a b z) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (chartTripleInverse a b z x).unit.symm ≪≫ ρ_ _)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (twiceExchangeHex x b a z) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (chartTripleInverse b a z x).unit.symm ≪≫ ρ_ _) := by
  let T : BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z)))
      (tensorHom (𝟙 b) (tensorHom (𝟙 a) (braiding x z))) _ _ :=
    (swapHeadNat (𝟙 a) (𝟙 b) (braiding x z)).symm
  let W := swapHeadChart a b z x
  let H := chartTripleHead a b z x
  let β := braidingNat (𝟙 x) (swapHead a b z)
  have h : ∀ c d : M, twiceExchangeHex x c d z =
      whiskerRightIso (blockExchange x c d z) _ ≪≫ blockExchangeHex x c d z := fun c d => by
    ext; simp [blockExchange_hex]
  rw [h, h]
  have k := (BicatSquare.isCompatible_paste_assoc (braidFace x a b z) T W).symm.trans
    (((((isCompatible_braidFace x a b z).pasteRight T).trans
        (isCompatible_blockExchangeHex x a b z)).pasteRight W).trans
      ((BicatSquare.isCompatible_paste_assoc β H W).trans
        (((BicatSquare.isCompatible_paste_invertSides H (chartTripleInverse a b z x)
            (chartTripleInverse b a z x)).pasteLeft β).trans
          (BicatSquare.isCompatible_paste_id β))))
  convert k using 1

end Canon.SymmetricMonoidalBicategoryData

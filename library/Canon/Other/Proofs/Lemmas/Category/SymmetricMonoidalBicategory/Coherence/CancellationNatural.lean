import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Cancellation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzagNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural

/-!
# The cancellation of pairs is natural in what follows

The cells cancelling an inserted against a removed pair are natural in the factor that follows the
pairs, so a cancellation commutes with whatever happens further to the right.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b z z' : M}
  {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}

/-- The square of the exchange of the second letters of two pairs in the factor behind them. -/
abbrev crossHeadNat (a b : M) {z z' : M} (h : z ⟶ z') :
    BicatSquare (crossHead a b z) (crossHead a b z')
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 a) (tensorHom (𝟙 b) h))))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)))) :=
  BicatSquare.tensor (BicatSquare.id (𝟙 a))
    (BicatSquare.paste (swapHeadNat (𝟙 b) (𝟙 a) (tensorHom (𝟙 b) h))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) (𝟙 b) h))
        (swapHeadNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 b) h))))

/-- The straightening next to a further second letter is natural. -/
theorem pairCancelSnd_natural (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (h : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (coevHeadNat c (tensorHom (𝟙 b) h))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) (𝟙 b) h))
          (evHeadNat e (tensorHom (𝟙 b) h))))
      (BicatSquare.id (tensorHom (𝟙 b) h)) (pairCancelSnd φ z) (pairCancelSnd φ z') := by
  dsimp only [pairCancelSnd]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cuspSndHead_natural _ _
      | exact evHeadSlide_natural _ _ _
      | apply IsCompatible.trans
      | exact (swapHeadInvolution_natural _ _ _).symm
      | exact (isCompatible_id_paste _).symm
    | exact isCompatible_paste_assoc _ _ _

/-- The cancellation of a pair against the pair behind it is natural in what follows. -/
theorem pairCancel_natural (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (h : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (coevHeadNat c (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)))
        (BicatSquare.paste (crossHeadNat a b h)
          (evHeadNat e (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)))))
      (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 b) h))) (pairCancel φ z)
      (pairCancel φ z') := by
  dsimp only [pairCancel, bicategoricalIsoComp, bicategoricalIso, comp₃TensorLeft]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact pairCancelSnd_natural _ _
      | exact evHeadSlide_natural _ _ _
      | exact (coevHeadSlide_natural _ _ _).symm
      | apply IsCompatible.trans
      | exact swapHeadInvolution_natural _ _ _
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_tensor_id _ _
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_swapHeadNat_squares _ _ _).symm

end Canon.SymmetricMonoidalBicategoryData

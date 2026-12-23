import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeToEnd

/-!
# Naturality of the exchange with a pair

The cell which replaces two exchanges of a factor with the members of a pair by one exchange with
their product is natural in the four factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d')

/-- The exchange with a pair is natural in the four factors. -/
theorem blockExchange_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat f g (tensorHom h k))
        (BicatSquare.tensor (BicatSquare.id g) (swapHeadNat f h k)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (associatorInvNat g h k))
        (BicatSquare.paste (swapHeadNat f (tensorHom g h) k)
          (associatorNat g h (tensorHom f k))))
      (blockExchange a b c d) (blockExchange a' b' c' d') := by
  refine BicatSquare.IsNatural.isCompatible (chartTripleInverse a b c d).counit
    (isNatural_blockExchange a b c d) (isNatural_blockExchange a' b' c' d')
    (φ := BicatSquare.tensor (BicatSquare.paste (swapHeadNat f g h)
      (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))) (BicatSquare.id k))
    (φ₁ := BicatSquare.tensor (BicatSquare.paste (braidingNat f (tensorHom g h))
      (associatorNat g h f)) (BicatSquare.id k))
    (p := tensorIso (hexagonExchange a b c) (Iso.refl _))
    (P := tensorIso (hexagonExchange a' b' c') (Iso.refl _))
    (μ := chartTripleNat f g h k) (ν := chartTripleNat g h f k) ?_ ?_ ?_
  · exact ((chartTripleHead_natural f g h k).compFaces
      (chartTripleTail_natural g f h k)).changeFaces
        (isCompatible_compTensorRight _ _ k) (BicatSquare.isCompatible_refl _)
  · let B := BicatSquare.paste
      (BicatSquare.tensor (braidingNat f (tensorHom g h)) (BicatSquare.id k))
      (BicatSquare.paste (associatorNat (tensorHom g h) f k) (associatorNat g h (tensorHom f k)))
    refine (((isCompatible_compTensorRight (braidingNat f (tensorHom g h))
        (associatorNat g h f) k).symm.pasteRight (chartTripleNat g h f k)).trans
      (BicatSquare.IsCompatible.trans ?_
        (((isModification.pentagonator_natural g h f k).pasteLeft
            (BicatSquare.tensor (braidingNat f (tensorHom g h)) (BicatSquare.id k))).trans
          (BicatSquare.IsCompatible.trans ?_
            (((BicatSquare.isCompatible_paste_mate
                (associatorNat f (tensorHom g h) k)).symm.pasteRight B).trans
              (BicatSquare.IsCompatible.trans ?_
                ((((isCompatible_paste_mate_tensorLeft f (associatorNat g h k)).pasteRight
                    (BicatSquare.paste (associatorInvNat f (tensorHom g h) k) B)).pasteLeft
                      (associatorNat f (tensorHom g h) k)).trans
                  (BicatSquare.IsCompatible.trans ?_
                    (BicatSquare.isCompatible_refl _)))))))) :)
    · convert BicatSquare.isCompatible_paste_assoc
        (BicatSquare.tensor (braidingNat f (tensorHom g h)) (BicatSquare.id k))
        (BicatSquare.tensor (associatorNat g h f) (BicatSquare.id k)) (chartTripleNat g h f k)
        using 1
      all_goals first
        | rfl
        | (ext; simp [BicategoricalCoherence.iso])
    · convert (BicatSquare.isCompatible_id_paste B).symm using 1
      all_goals first
        | rfl
        | (ext; simp [BicategoricalCoherence.iso])
    · convert (BicatSquare.isCompatible_paste_assoc (associatorNat f (tensorHom g h) k)
          (associatorNat f (tensorHom g h) k).mate B).trans
        ((BicatSquare.isCompatible_id_paste
          (BicatSquare.paste (associatorInvNat f (tensorHom g h) k) B)).symm.pasteLeft
            (associatorNat f (tensorHom g h) k)) using 1
      all_goals first
        | rfl
        | (ext; simp [BicategoricalCoherence.iso])
    · let A := associatorInvNat f (tensorHom g h) k
      let P := BicatSquare.tensor (braidingNat f (tensorHom g h)) (BicatSquare.id k)
      let Q := associatorNat (tensorHom g h) f k
      let R := associatorNat g h (tensorHom f k)
      let T := BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k)
      let T' := BicatSquare.tensor (BicatSquare.id f) (associatorInvNat g h k)
      convert ((BicatSquare.isCompatible_paste_assoc T T' (BicatSquare.paste A B)).pasteLeft
          (associatorNat f (tensorHom g h) k)).trans
        ((BicatSquare.isCompatible_paste_assoc (associatorNat f (tensorHom g h) k) T
            (BicatSquare.paste T' (BicatSquare.paste A B))).symm.trans
          ((((BicatSquare.isCompatible_paste_assoc P Q R).symm.pasteLeft A).trans
            (BicatSquare.isCompatible_paste_assoc A (BicatSquare.paste P Q) R).symm).pasteLeft
              T' |>.pasteLeft (chartTripleNat f g h k))) using 1
      all_goals first
        | rfl
        | (ext; simp [BicategoricalCoherence.iso])
  · exact (hexagonExchange_natural f g h).tensor (BicatSquare.isCompatible_refl _)

end Canon.SymmetricMonoidalBicategoryData

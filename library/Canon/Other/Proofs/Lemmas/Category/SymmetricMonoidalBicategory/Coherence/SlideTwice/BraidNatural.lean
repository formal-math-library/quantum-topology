import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeToEnd

/-!
# Naturality of the braid relation between exchanges

The braid relation of three factors and the braid relation between exchanges are natural in all
factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d')

/-- The braid relation of three factors is natural. -/
theorem braidTriple_natural :
    IsCompatible
      (BicatSquare.paste (swapHeadNat f g h)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))
          (swapHeadNat g h f)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
        (BicatSquare.paste (swapHeadNat f h g)
          (BicatSquare.tensor (BicatSquare.id h) (braidingNat f g))))
      (braidTriple a b c) (braidTriple a' b' c') := by
  dsimp only [braidTriple]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact hexagonExchange_natural _ _ _
      | exact (hexagonExchange_natural _ _ _).symm
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_associator_unit _ _ _).symm
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_braidingNat_squares _ _).symm

/-- The braid relation between exchanges is natural in the four factors. -/
theorem swapHeadBraid_natural :
    IsCompatible
      (BicatSquare.paste (swapHeadNat f g (tensorHom h k))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (swapHeadNat f h k))
          (swapHeadNat g h (tensorHom f k))))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g h k))
        (BicatSquare.paste (swapHeadNat f h (tensorHom g k))
          (BicatSquare.tensor (BicatSquare.id h) (swapHeadNat f g k))))
      (swapHeadBraid a b c d) (swapHeadBraid a' b' c' d') :=
  IsNatural.isCompatible (chartTripleInverse a b c d).counit
    (BicatSquare.isNatural_transport (chartTripleInverse a b c d)
      (chartTripleBraidLeft a b c d) (chartTripleBraidRight a b c d)
      (tensorIso (braidTriple a b c) (Iso.refl _)))
    (BicatSquare.isNatural_transport (chartTripleInverse a' b' c' d')
      (chartTripleBraidLeft a' b' c' d') (chartTripleBraidRight a' b' c' d')
      (tensorIso (braidTriple a' b' c') (Iso.refl _)))
    (μ := chartTripleNat f g h k) (ν := chartTripleNat h g f k)
    (((chartTripleHead_natural f g h k).compFaces
      ((chartTripleTail_natural g f h k).compFaces (chartTripleHead_natural g h f k))).changeFaces
        (isCompatible_comp₃TensorRight _ _ _ k) (isCompatible_refl _))
    (((chartTripleTail_natural f g h k).compFaces
      ((chartTripleHead_natural f h g k).compFaces (chartTripleTail_natural h f g k))).changeFaces
        (isCompatible_comp₃TensorRight _ _ _ k) (isCompatible_refl _))
    ((braidTriple_natural f g h).tensor (isCompatible_refl _))

end Canon.SymmetricMonoidalBicategoryData

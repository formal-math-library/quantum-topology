import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Compatible
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse

/-!
# Naturality of the braid relation in what follows

The braid relation with a further factor commutes with squares of exchanges along a 1-morphism in
that factor.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The comparison of three identities with the identity of their product. -/
abbrev tensorId₃ (a b c : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (𝟙 c)) ≅ 𝟙 (tensorObj a (tensorObj b c)) :=
  tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)

/-- The braiding in the last two of three factors, at identities. -/
theorem tensor_braidingNat_id (a b c : M) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidingNat (𝟙 b) (𝟙 c)) =
      BicatSquare.changeSides (tensorId₃ a b c).symm (tensorId₃ a c b).symm
        (BicatSquare.idSides (tensorHom (𝟙 a) (braiding b c))) := by
  rw [isTransformation.braidingNat_id', BicatSquare.id_id,
    ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a)), BicatSquare.tensor_changeSides,
    BicatSquare.tensor_idSides, BicatSquare.changeSides_changeSides]
  congr 1

/-- The braid relation is natural in what follows. -/
theorem swapHeadBraid_natural_last (a b c : M) {d d' : M} (k : d ⟶ d') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 c) k))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (swapHeadNat (𝟙 a) (𝟙 c) k))
          (swapHeadNat (𝟙 b) (𝟙 c) (tensorHom (𝟙 a) k))))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) (𝟙 c) k))
        (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 c) (tensorHom (𝟙 b) k))
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (swapHeadNat (𝟙 a) (𝟙 b) k))))
      (swapHeadBraid a b c d) (swapHeadBraid a b c d') := by
  have hT : BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 b) (𝟙 c))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (braidingNat (𝟙 a) (𝟙 c)))
          (swapHeadNat (𝟙 b) (𝟙 c) (𝟙 a))))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidingNat (𝟙 b) (𝟙 c)))
        (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 c) (𝟙 b))
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (braidingNat (𝟙 a) (𝟙 b)))))
      (braidTriple a b c) (braidTriple a b c) := by
    simp only [swapHeadNat_id, tensor_braidingNat_id, BicatSquare.paste_changeSides,
      BicatSquare.paste_idSides]
    exact BicatSquare.isCompatible_changeSides_idSides _
  exact BicatSquare.IsNatural.isCompatible (chartTripleInverse a b c d).counit
    (BicatSquare.isNatural_transport (chartTripleInverse a b c d) (chartTripleBraidLeft a b c d)
      (chartTripleBraidRight a b c d) (tensorIso (braidTriple a b c) (Iso.refl _)))
    (BicatSquare.isNatural_transport (chartTripleInverse a b c d')
      (chartTripleBraidLeft a b c d') (chartTripleBraidRight a b c d')
      (tensorIso (braidTriple a b c) (Iso.refl _)))
    (((chartTripleHead_natural (𝟙 a) (𝟙 b) (𝟙 c) k).compFaces
      ((chartTripleTail_natural (𝟙 b) (𝟙 a) (𝟙 c) k).compFaces
        (chartTripleHead_natural (𝟙 b) (𝟙 c) (𝟙 a) k))).changeFaces
      (isCompatible_comp₃TensorRight _ _ _ k) (BicatSquare.isCompatible_refl _))
    (((chartTripleTail_natural (𝟙 a) (𝟙 b) (𝟙 c) k).compFaces
      ((chartTripleHead_natural (𝟙 a) (𝟙 c) (𝟙 b) k).compFaces
        (chartTripleTail_natural (𝟙 c) (𝟙 a) (𝟙 b) k))).changeFaces
      (isCompatible_comp₃TensorRight _ _ _ k) (BicatSquare.isCompatible_refl _))
    (hT.tensor (BicatSquare.isCompatible_refl _))

end Canon.SymmetricMonoidalBicategoryData

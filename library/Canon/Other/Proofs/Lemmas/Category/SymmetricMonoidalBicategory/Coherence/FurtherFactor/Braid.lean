import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Tail

/-!
# The braid relation past two further factors

The braid relation with a further factor, tensored with a fifth object, agrees with the braid
relation at the product of the last two factors, along the squares of exchanges between the two
bracketings.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The squares of the left side of the braid relation, past a fifth factor. -/
abbrev furtherBraidLeft (a b c d e : M) :
    BicatSquare (furtherChart a b c d e) (furtherChart c b a d e)
      (tensorHom (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d) ≫
        swapHead b c (tensorObj a d)) (𝟙 e))
      (swapHead a b (tensorObj c (tensorObj d e)) ≫
        tensorHom (𝟙 b) (swapHead a c (tensorObj d e)) ≫
          swapHead b c (tensorObj a (tensorObj d e))) :=
  BicatSquare.changeSides (comp₃TensorRight _ _ _ e) (Iso.refl _)
    (BicatSquare.comp (furtherHead a b c d e).symm
      (BicatSquare.comp (furtherTail b a c d e).symm (furtherHead b c a d e).symm))

/-- The squares of the right side of the braid relation, past a fifth factor. -/
abbrev furtherBraidRight (a b c d e : M) :
    BicatSquare (furtherChart a b c d e) (furtherChart c b a d e)
      (tensorHom (tensorHom (𝟙 a) (swapHead b c d) ≫ swapHead a c (tensorObj b d) ≫
        tensorHom (𝟙 c) (swapHead a b d)) (𝟙 e))
      (tensorHom (𝟙 a) (swapHead b c (tensorObj d e)) ≫
        swapHead a c (tensorObj b (tensorObj d e)) ≫
          tensorHom (𝟙 c) (swapHead a b (tensorObj d e))) :=
  BicatSquare.changeSides (comp₃TensorRight _ _ _ e) (Iso.refl _)
    (BicatSquare.comp (furtherTail a b c d e).symm
      (BicatSquare.comp (furtherHead a c b d e).symm (furtherTail c a b d e).symm))

/-- The braid relation is natural between the bracketings of five factors. -/
theorem isNatural_swapHeadBraid_further (a b c d e : M) :
    BicatSquare.IsNatural (furtherBraidLeft a b c d e) (furtherBraidRight a b c d e)
      (tensorIso (swapHeadBraid a b c d) (Iso.refl (𝟙 e))).hom
      (swapHeadBraid a b c (tensorObj d e)).hom := by
  let p := tensorIso (tensorIso (braidTriple a b c) (Iso.refl (𝟙 d))) (Iso.refl (𝟙 e))
  let P := tensorIso (braidTriple a b c) (Iso.refl (𝟙 (tensorObj d e)))
  have hq : BicatSquare.IsNatural _ _ p.hom
      (tensorIso (swapHeadBraid a b c d) (Iso.refl (𝟙 e))).hom :=
    (BicatSquare.isNatural_transport (chartTripleInverse a b c d) (chartTripleBraidLeft a b c d)
      (chartTripleBraidRight a b c d) (tensorIso (braidTriple a b c) (Iso.refl _))).tensor
      (BicatSquare.isNatural_id (𝟙 (𝟙 e)))
  have hQ : BicatSquare.IsNatural _ _ P.hom (swapHeadBraid a b c (tensorObj d e)).hom :=
    BicatSquare.isNatural_transport (chartTripleInverse a b c (tensorObj d e))
      (chartTripleBraidLeft a b c (tensorObj d e)) (chartTripleBraidRight a b c (tensorObj d e)) P
  have hp : BicatSquare.IsCompatible _ _ p P :=
    BicatSquare.IsNatural.isCompatible_symm (p := p) (q := P)
      (associatorNatFirst_natural (braidTriple a b c).hom d e)
  have hL := ((isCompatible_chartTripleHead_further a b c d e).compFaces
      ((isCompatible_chartTripleTail_further b a c d e).compFaces
        (isCompatible_chartTripleHead_further b c a d e))).changeFaces
    (isCompatible_associatorNatFirst_comp₃ _ _ _ d e)
    (isCompatible_changeSides_symm (comp₃TensorRight _ _ _ e) (Iso.refl _) _)
  have hR := ((isCompatible_chartTripleTail_further a b c d e).compFaces
      ((isCompatible_chartTripleHead_further a c b d e).compFaces
        (isCompatible_chartTripleTail_further c a b d e))).changeFaces
    (isCompatible_associatorNatFirst_comp₃ _ _ _ d e)
    (isCompatible_changeSides_symm (comp₃TensorRight _ _ _ e) (Iso.refl _) _)
  simp only [chartTripleBraidLeft, chartTripleBraidRight] at hq hQ
  rw [tensor_id_changeSides, tensor_id_changeSides, tensor_id_comp, tensor_id_comp,
    tensor_id_comp, tensor_id_comp, BicatSquare.comp_changeSides_right,
    BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides, tensorIso_refl, tensorIso_refl] at hq
  simp only [comp₃TensorRight, Iso.trans_refl, Iso.trans_assoc] at hq hL hR
  have h := (BicatSquare.IsNatural.isCompatible
    ((chartTripleInverse a b c d).tensorRight e).counit hq hQ hL hR hp).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, BicatSquare.paste_symm,
    BicatSquare.paste_symm] at h
  exact h

end Canon.SymmetricMonoidalBicategoryData

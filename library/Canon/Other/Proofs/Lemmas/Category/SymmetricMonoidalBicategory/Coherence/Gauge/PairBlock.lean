import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.InvertSidesNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.SlideLayers

/-!
# A factor moved in front of a pair

A factor behind a pair moves to its front by two exchanges, which are inverse to the two exchanges
moving it back. Behind the bracketing they are one exchange of the product of the pair with the
factor, naturally in the factor and in what follows it.

## Main definitions

* `pullPair`: a factor exchanged to the front of a pair.
* `blockPull`: this is the exchange of the product of the pair with the factor.

## Main results

* `blockPull_natural`: the comparison is natural.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicategoricalCoherence BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A factor exchanged from behind two factors to their front. -/
abbrev pullPair (x a b z : M) :
    tensorObj a (tensorObj b (tensorObj x z)) ⟶ tensorObj x (tensorObj a (tensorObj b z)) :=
  tensorHom (𝟙 a) (swapHead b x z) ≫ swapHead a x (tensorObj b z)

/-- An exchange has the opposite exchange as inverse. -/
abbrev swapHeadInverse (x y z : M) : WeakInverse (swapHead x y z) (swapHead y x z) :=
  ⟨(swapHeadInvolution x y z).symm, swapHeadInvolution y x z⟩

/-- Exchanging a factor with a pair has the opposite exchanges as inverse. -/
abbrev swapPairInverse (x a b z : M) : WeakInverse (swapPair x a b z) (pullPair x a b z) :=
  (swapHeadInverse x a (tensorObj b z)).comp
    ⟨(tensorId a _).symm ≪≫ tensorIso (Iso.refl _) (swapHeadInvolution x b z).symm ≪≫
        (compTensorLeft a _ _).symm,
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (swapHeadInvolution b x z) ≪≫ tensorId a _⟩

/-- The exchange of the product of a pair with a factor moves the factor to the front. -/
def blockPull (x a b z : M) :
    BicatSquare (swapHead (tensorObj a b) x z) (pullPair x a b z)
      (associator a b (tensorObj x z)).hom (tensorHom (𝟙 x) (associator a b z).hom) :=
  BicatSquare.invertSides (pairInsertSquare x a b z) (swapHeadInverse x (tensorObj a b) z)
    (swapPairInverse x a b z)

variable {a b x x' z z' : M} (f : x ⟶ x') (k : z ⟶ z')

/-- The square of two exchanges of a factor with a pair. -/
abbrev swapPairNat (a b : M) : BicatSquare (swapPair x a b z) (swapPair x' a b z')
    (tensorHom f (tensorHom (𝟙 a) (tensorHom (𝟙 b) k)))
    (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom f k))) :=
  BicatSquare.paste (swapHeadNat f (𝟙 a) (tensorHom (𝟙 b) k))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat f (𝟙 b) k))

/-- The square of a factor exchanged to the front of a pair. -/
abbrev pullPairNat (a b : M) : BicatSquare (pullPair x a b z) (pullPair x' a b z')
    (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom f k)))
    (tensorHom f (tensorHom (𝟙 a) (tensorHom (𝟙 b) k))) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) f k))
    (swapHeadNat (𝟙 a) f (tensorHom (𝟙 b) k))

/-- The exchange with a product splits naturally. -/
theorem pairInsertSquare_natural :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (associatorNat (𝟙 a) (𝟙 b) k))
        (swapPairNat f k a b))
      (BicatSquare.paste (swapHeadNat f (tensorHom (𝟙 a) (𝟙 b)) k)
        (associatorNat (𝟙 a) (𝟙 b) (tensorHom f k)))
      (pairInsertSquare x a b z) (pairInsertSquare x' a b z') := by
  dsimp only [pairInsertSquare, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact blockExchange_natural _ _ _ _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | exact (isCompatible_tensor_id _ _).symm
      | exact isCompatible_tensor_id _ _
      | exact (isCompatible_paste_mate_tensorLeft f (associatorNat (𝟙 a) (𝟙 b) k)).symm
    | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The comparison of the two ways of moving a factor to the front is natural. -/
theorem blockPull_natural :
    IsCompatible
      (BicatSquare.paste (associatorNat (𝟙 a) (𝟙 b) (tensorHom f k)) (pullPairNat f k a b))
      (BicatSquare.paste (swapHeadNat (tensorHom (𝟙 a) (𝟙 b)) f k)
        (BicatSquare.tensor (BicatSquare.id f) (associatorNat (𝟙 a) (𝟙 b) k)))
      (blockPull x a b z) (blockPull x' a b z') := by
  refine (pairInsertSquare_natural f k).invertSides (swapHeadInvolution_natural _ _ _)
    (isCompatible_comp_unit (swapHeadInvolution_natural _ _ _).symm ?_).symm
  let A := BicatSquare.id (𝟙 a)
  exact (isCompatible_tensor_id (𝟙 a) _).symm.trans
    (((isCompatible_refl A).tensor (swapHeadInvolution_natural f (𝟙 b) k).symm).trans
      (isCompatible_compTensorLeft (𝟙 a) _ _).symm)

end Canon.SymmetricMonoidalBicategoryData

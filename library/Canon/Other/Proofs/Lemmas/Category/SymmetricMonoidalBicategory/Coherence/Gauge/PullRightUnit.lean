import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.ExchangeRightUnit
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullBlock

/-!
# A pair moved past a factor, with the unit for its tail

A factor moved in front of a pair with the unit for its tail is, behind the right unitors, the
hexagonator `S`: this inverts the statement for the splitting of an exchange and `R`.

## Main definitions

* `pullPairRightUnit`: two exchanges to the front with a unit tail.

## Main results

* `isNatural_blockPull_rightUnit`: the passage is the hexagonator `S`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two exchanges to the front with the unit for their tail are the bare ones. -/
abbrev pullPairRightUnit (x a b : M) :
    BicatSquare (tensorHom (𝟙 a) (braiding b x) ≫ swapHead a x b) (pullPair x a b unit)
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (rightUnitor x).hom))
      (tensorHom (𝟙 x) (tensorHom (𝟙 a) (rightUnitor b).hom)) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadRightUnit b x))
    (swapHeadNat (𝟙 a) (𝟙 x) (rightUnitor b).hom)

/-- A factor moved in front of a pair, with the unit for its tail, is the hexagonator `S`. -/
theorem isNatural_blockPull_rightUnit (x a b : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadRightUnit (tensorObj a b) x) (blockPull x a b unit))
      (BicatSquare.comp (shiftSquare a b x) (pullPairRightUnit x a b))
      (associatorNatThird a b (rightUnitor x).hom).hom
      (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (rightUnit a b).symm ≪≫ (λ_ _).symm).hom := by
  have hA : Inverts
      (BicatSquare.comp (swapHeadRightUnit x (tensorObj a b)) (pairInsertSquare x a b unit))
      (BicatSquare.comp (swapHeadRightUnit (tensorObj a b) x) (blockPull x a b unit))
      (syllepsis x (tensorObj a b)).symm (swapPairInverse x a b unit).unit.symm :=
    Inverts.comp (swapHeadRightUnit_involution x (tensorObj a b))
      (inverts_invertSides (pairInsertSquare x a b unit) (swapHeadInverse x (tensorObj a b) unit)
        (swapPairInverse x a b unit))
  let i := swapHeadInverse x a b
  let j := WeakInverse.tensorLeft a (braidingInverse x b)
  have hs : Inverts (hexagonSquare x a b) (shiftSquare a b x)
      (syllepsis x (tensorObj a b)).symm (i.comp j).unit.symm := by
    rw [← invertSides_hexagonSquare x a b]
    exact inverts_invertSides _ _ _
  have ht : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadRightUnit x b))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadRightUnit b x)))
      (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 x) (rightUnitor b).hom))) j.unit.symm
      (WeakInverse.tensorLeft a (swapHeadInverse x b unit)).unit.symm := by
    have h : Inverts _ _ _ _ := Inverts.tensor (isCompatible_id_paste (BicatSquare.id (𝟙 a)))
      (swapHeadRightUnit_involution x b)
    simp only [Inverts] at h
    convert h using 1
    all_goals
      ext
      simp [j, tensorCancel]
      erw [← tensor.map₂_comp_assoc]
      simp
  have hp : Inverts (swapPairRightUnit x a b) (pullPairRightUnit x a b) (i.comp j).unit.symm
      (swapPairInverse x a b unit).unit.symm :=
    isCompatible_cancel₂ (i := i) (i' := swapHeadInverse x a (tensorObj b unit)) (j := j)
      (j' := WeakInverse.tensorLeft a (swapHeadInverse x b unit))
      (swapHeadInvolution_natural (𝟙 x) (𝟙 a) (rightUnitor b).hom) ht
  exact IsNatural.of_inverts (syllepsis (tensorObj a b) x).symm
    (isNatural_pairInsertSquare_rightUnit x a b) hA (hs.comp hp)

end Canon.SymmetricMonoidalBicategoryData

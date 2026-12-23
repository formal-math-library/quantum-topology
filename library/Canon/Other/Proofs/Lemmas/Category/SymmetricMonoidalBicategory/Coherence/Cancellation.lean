import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Cancellation of an inserted and a removed pair

A pair inserted in front of a pair, exchanged with it in the second letters and removed, leaves
the other pair: the inserted and the removed pair cancel by one zigzag. This is the elementary
contraction by which a composite of elbows and exchanges is brought to inserted pairs alone.

## Main definitions

* `pairCross`: the word exchanging the second letters of the first two pairs.
* `pairCancel`: an insertion, this exchange and a removal compose to an identity.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

/-- The second letters of the first two pairs change places. -/
@[reducible]
def pairCross {O : Type o} (a b : O) (L : List O) :
    SwapWord (a :: b :: a :: b :: L) (a :: b :: a :: b :: L) :=
  .lift a (.comp (.swap b a (b :: L)) (.comp (.lift a (.swap b b L)) (.swap a b (b :: L))))

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]

/-- The 1-morphism of the exchange of the second letters of two pairs in front of `z`. -/
abbrev crossHead (a b z : M) :
    tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) ⟶
      tensorObj a (tensorObj b (tensorObj a (tensorObj b z))) :=
  tensorHom (𝟙 a) (swapHead b a (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead b b z) ≫
    swapHead a b (tensorObj b z))

variable {a b : M} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}

/-- An inserted pair whose second letter meets the first letter of a removed pair next to a further
second letter is straightened. -/
def pairCancelSnd (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (z : M) :
    coevHead c (tensorObj b z) ≫ tensorHom (𝟙 a) (swapHead b b z) ≫ evHead e (tensorObj b z) ≅
      𝟙 (tensorObj b z) :=
  whiskerLeftIso (coevHead c (tensorObj b z))
      ((λ_ _).symm ≪≫
        whiskerRightIso (swapHeadInvolution a b (tensorObj b z)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (swapHead a b (tensorObj b z)) (evHeadSlide e b z)) ≪≫
    cuspSndHead φ z

/-- A pair inserted in front of a pair, crossed with it and removed, cancels. -/
def pairCancel (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (z : M) :
    coevHead c (tensorObj a (tensorObj b z)) ≫ crossHead a b z ≫
        evHead e (tensorObj a (tensorObj b z)) ≅
      𝟙 (tensorObj a (tensorObj b z)) :=
  whiskerRightIso (coevHeadSlide c a (tensorObj b z)).symm _ ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (coevHead c (tensorObj b z)) ≫
        swapHead a a (tensorObj b (tensorObj b z)))
      (whiskerRightIso
        (compTensorLeft a (swapHead a b (tensorObj b z)) _ ≪≫
          tensorIso (Iso.refl _)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a b (tensorObj b z)) _ ≪≫
              λ_ _) ≪≫
          (compTensorLeft a (tensorHom (𝟙 a) (swapHead b b z))
            (swapHead a b (tensorObj b z))).symm)
        (evHead e (tensorObj a (tensorObj b z)))) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (coevHead c (tensorObj b z)))
      (whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) (swapHead b b z)).symm
        (tensorHom (𝟙 a) (swapHead a b (tensorObj b z)) ≫
          evHead e (tensorObj a (tensorObj b z)))) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (coevHead c (tensorObj b z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead b b z)))
      (evHeadSlide e a (tensorObj b z)) ≪⊗≫
    (comp₃TensorLeft a (coevHead c (tensorObj b z)) (tensorHom (𝟙 a) (swapHead b b z))
        (evHead e (tensorObj b z)) ≪≫
      tensorIso (Iso.refl _) (pairCancelSnd φ z) ≪≫ tensorId a (tensorObj b z))

end Canon.SymmetricMonoidalBicategoryData

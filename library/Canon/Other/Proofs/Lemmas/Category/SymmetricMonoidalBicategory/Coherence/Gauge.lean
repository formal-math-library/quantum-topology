import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Pairs inserted at the head, and their exchanges

A stack of pairs inserted at the head absorbs the exchanges of whole pairs: a word of exchanges on
the places of the pairs, doubled to the letters, is absorbed by an invertible 2-cell.

## Main definitions

* `pairList a b L`, `pairsHom`: one pair for each entry of `L`, and the 1-morphism inserting them.
* `SwapWord.double`: a word on the places of pairs, as a word on their letters.
* `pairsGauge`: the cell absorbing a doubled word.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o}

/-- The letters of one pair for each entry. -/
@[reducible]
def pairList (a b : O) : List Unit → List O
  | [] => []
  | _ :: L => a :: b :: pairList a b L

/-- Two pairs at the head change places. -/
@[reducible]
def blockSwap (a b : O) (L : List O) : SwapWord (a :: b :: a :: b :: L) (a :: b :: a :: b :: L) :=
  .comp (.lift a (.swap b a (b :: L)))
    (.comp (.swap a a (b :: b :: L))
      (.comp (.lift a (.lift a (.swap b b L))) (.lift a (.swap a b (b :: L)))))

/-- A word on the places of pairs, as a word on their letters. -/
@[reducible]
def SwapWord.double (a b : O) : ∀ {L L' : List Unit}, SwapWord L L' →
    SwapWord (pairList a b L) (pairList a b L')
  | _, _, .id L => .id (pairList a b L)
  | _, _, .swap _ _ L => blockSwap a b (pairList a b L)
  | _, _, .comp e e' => .comp (SwapWord.double a b e) (SwapWord.double a b e')
  | _, _, .lift _ e => .lift a (.lift b (SwapWord.double a b e))

variable (obj : O → M) {a b : O} (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The insertion of one pair for each entry, all at the head. -/
@[reducible]
def pairsHom : ∀ L : List Unit, nest obj [] ⟶ nest obj (pairList a b L)
  | [] => 𝟙 _
  | _ :: L => pairsHom L ≫ coevHead c (nest obj (pairList a b L))

/-- Two inserted pairs absorb their exchange. -/
def coevHeadTwiceBlockSwap (L : List O) :
    coevHead c (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) ≫
        (blockSwap a b L).eval obj ≅
      coevHead c (nest obj L) ≫ coevHead c (nest obj (a :: b :: L)) :=
  (α_ _ _ _).symm ≪≫
  whiskerRightIso (coevHeadNat c (coevHead c (nest obj L))) _ ≪⊗≫
    whiskerLeftIso (coevHead c (nest obj L) ≫
        tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (coevHead c (nest obj L))) ≫
        tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj a) (tensorObj (obj b) (nest obj L))))
      (whiskerRightIso
        (swapHeadNat (𝟙 (obj a)) (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))).symm
        (tensorHom (𝟙 (obj a))
          (swapHead (obj a) (obj b) (tensorObj (obj b) (nest obj L))))) ≪⊗≫
    whiskerLeftIso (coevHead c (nest obj L))
      (whiskerRightIso
        (comp₃TensorLeft (obj a) (tensorHom (𝟙 (obj b)) (coevHead c (nest obj L)))
            (swapHead (obj b) (obj a) (tensorObj (obj b) (nest obj L)))
            (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj b) (nest obj L))) ≪≫
          tensorIso (Iso.refl _) (coevHeadSlide c (obj b) (nest obj L)))
        (swapHead (obj a) (obj a) (tensorObj (obj b) (tensorObj (obj b) (nest obj L))) ≫
          tensorHom (𝟙 (obj a))
            (swapHead (obj a) (obj b) (tensorObj (obj b) (nest obj L))))) ≪⊗≫
    whiskerLeftIso (coevHead c (nest obj L))
      (coevHeadSlide c (obj a) (tensorObj (obj b) (nest obj L)))

/-- The pairs inserted for the source of a word, followed by the doubled word, are the pairs
inserted for its target. -/
def pairsGauge : ∀ {L L' : List Unit} (w : SwapWord L L'),
    pairsHom obj c L ≫ (w.double a b).eval obj ≅ pairsHom obj c L'
  | _, _, .id L => ρ_ (pairsHom obj c L)
  | _, _, .swap _ _ L =>
      α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (pairsHom obj c L) (coevHeadTwiceBlockSwap obj c (pairList a b L)) ≪≫
        (α_ _ _ _).symm
  | _, _, .comp e e' =>
      (α_ _ _ _).symm ≪≫ whiskerRightIso (pairsGauge e) _ ≪≫ pairsGauge e'
  | _, _, .lift _ (L := L) (L' := L') e =>
      α_ _ _ _ ≪≫
        whiskerLeftIso (pairsHom obj c L) (coevHeadNat c ((e.double a b).eval obj)).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (pairsGauge e) (coevHead c (nest obj (pairList a b L')))

end Canon.SymmetricMonoidalBicategoryData

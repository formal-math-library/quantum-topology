import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.BraidNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.StructureCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Words

/-!
# Words of exchanges and their moves are natural in the letters

A family of 1-morphisms between two assignments of objects to letters gives a 1-morphism between
the nested products. Every word of exchanges has a square along these, and every move is natural
along the squares.

## Main definitions

* `nestMap`: the 1-morphism of nested products of a family.
* `SwapWord.evalNat`: the square of a word along a family.

## Main results

* `SwapMove.eval_natural`: moves are natural along families.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj obj' : O → M} (f : ∀ x, obj x ⟶ obj' x)

/-- The tensor product of a family of 1-morphisms over a list, nested to the right. -/
@[reducible]
def nestMap : ∀ L : List O, nest obj L ⟶ nest obj' L
  | [] => 𝟙 _
  | x :: L => tensorHom (f x) (nestMap L)

/-- The square of a word of exchanges along a family. -/
@[reducible]
def SwapWord.evalNat : ∀ {L L' : List O} (e : SwapWord L L'),
    BicatSquare (e.eval obj) (e.eval obj') (nestMap f L) (nestMap f L')
  | _, _, .id L => BicatSquare.id (nestMap f L)
  | _, _, .swap x y L => swapHeadNat (f x) (f y) (nestMap f L)
  | _, _, .comp e e' => BicatSquare.paste (SwapWord.evalNat e) (SwapWord.evalNat e')
  | _, _, .lift x e => BicatSquare.tensor (BicatSquare.id (f x)) (SwapWord.evalNat e)

/-- A move of words is natural along a family. -/
theorem SwapMove.eval_natural : ∀ {L L' : List O} {p q : SwapWord L L'} (m : SwapMove p q),
    BicatSquare.IsCompatible (p.evalNat f) (q.evalNat f) (m.eval obj) (m.eval obj') := by
  intro L L' p q m
  induction m with
  | involution x y L => exact swapHeadInvolution_natural _ _ _
  | slide x y e =>
    exact (isCompatible_swapHeadNat_squares (BicatSquare.id (f x)) (BicatSquare.id (f y))
      (e.evalNat f)).symm
  | braid x y z L => exact swapHeadBraid_natural _ _ _ _
  | assoc e e' e'' => exact BicatSquare.isCompatible_paste_assoc _ _ _
  | leftUnit e => exact BicatSquare.isCompatible_id_paste _
  | rightUnit e => exact BicatSquare.isCompatible_paste_id _
  | liftComp x e e' => exact isCompatible_compTensorLeft (f x) _ _
  | liftId x L => exact BicatSquare.isCompatible_tensor_id _ _
  | refl e => exact BicatSquare.isCompatible_refl _
  | symm m ih => exact ih.symm
  | trans m n ih ih' => exact ih.trans ih'
  | whiskerLeft e m ih => exact ih.pasteLeft _
  | whiskerRight m e ih => exact ih.pasteRight _
  | lift x m ih => exact (BicatSquare.isCompatible_refl _).tensor ih

end Canon.SymmetricMonoidalBicategoryData

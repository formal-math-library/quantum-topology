import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairLayer
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPrism

/-!
# The slide of an exchange past a removed pair

Two letters slide past a removed pair one after the other, and this computes the slide of their
exchange: the move between the two orders is the braid relation with the pair.

## Main results

* `slideTwiceEv`: the agreement.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} (obj : O → M)

/-- The slide of an exchange past a removed pair is computed by sliding both letters. -/
theorem slideTwiceEv {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit) :
    SlideTwiceEv obj e := fun x y L => ⟨SwapMove.pairBraid x y a b L, by
  rw [SwapMove.pairBraid_eval]
  exact evHeadSlide_exchange e (obj x) (obj y) (nest obj L) _
    (isNatural_pairLayer (obj x) (obj y) (obj a) (obj b) (nest obj L))
    (swapUnitSquare_exchange (obj x) (obj y) (nest obj L))⟩

end Canon.SymmetricMonoidalBicategoryData

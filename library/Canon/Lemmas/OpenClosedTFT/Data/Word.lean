/-
The data on the letters of words.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Basic
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces

/-!
# Data on words

The places of the circles and of the intervals of a concatenation are those of the two words;
a reindexed cylinder has one component for every letter, the interval at one end and that at the
other end following each other along the boundary.

## Main definitions

* `OpenClosedTFT.Circles.append`, `OpenClosedTFT.Intervals.append`.
* `OpenClosedTFT.Circles.cast`, `OpenClosedTFT.Intervals.cast`: equal words.
* `OpenClosedTFT.SurfaceDatum.cylinderDatum ec ea`: the datum of a reindexed cylinder.
-/

open Equiv

namespace OpenClosedTFT

/-- The circles of a concatenation. -/
def Circles.append : ∀ a b : List (Fin 2), Circles (a ++ b) ≃ Circles a ⊕ Circles b
  | [], b => (Equiv.emptySum Empty (Circles b)).symm
  | x :: a, b =>
    ((Equiv.refl (PLift (x = 0))).sumCongr (Circles.append a b)).trans
      (Equiv.sumAssoc (PLift (x = 0)) (Circles a) (Circles b)).symm

/-- The intervals of a concatenation. -/
def Intervals.append : ∀ a b : List (Fin 2), Intervals (a ++ b) ≃ Intervals a ⊕ Intervals b
  | [], b => (Equiv.emptySum Empty (Intervals b)).symm
  | x :: a, b =>
    ((Equiv.refl (PLift (x = 1))).sumCongr (Intervals.append a b)).trans
      (Equiv.sumAssoc (PLift (x = 1)) (Intervals a) (Intervals b)).symm

/-- The circles of equal words. -/
def Circles.cast {a b : List (Fin 2)} (h : a = b) : Circles a ≃ Circles b :=
  Equiv.cast (congrArg Circles h)

/-- The intervals of equal words. -/
def Intervals.cast {a b : List (Fin 2)} (h : a = b) : Intervals a ≃ Intervals b :=
  Equiv.cast (congrArg Intervals h)

namespace SurfaceDatum

variable {γ γ' α α' : Type}

/-- The datum of the cylinder over circles `γ` and intervals `α` whose second end is reindexed by
`ec` and `ea`: a component for every piece, without windows and of genus zero; an interval and
its other end follow each other. -/
def cylinderDatum [Finite γ] [Finite α] (ec : γ ≃ γ') (ea : α ≃ α') :
    SurfaceDatum.{0, 0, 0} (γ ⊕ γ') (α ⊕ α') where
  Comp := γ ⊕ α
  circ := Sum.elim Sum.inl (Sum.inl ∘ ec.symm)
  intv := Sum.elim Sum.inr (Sum.inr ∘ ea.symm)
  succ := (Equiv.sumCongr ea ea.symm).trans (Equiv.sumComm α' α)
  intv_succ := by rintro (a | a) <;> simp
  windows _ := 0
  genus _ := 0

end SurfaceDatum

end OpenClosedTFT

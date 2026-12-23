/-
Homotopy pullback squares of Kan complexes.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyPullback

/-!
# The two notions of a homotopy pullback square agree

`HigherCat.IsHomotopyPullback` asks a square of simplicial sets to be a homotopy pullback after
some replacement by Kan complexes. `Canon.IsHomotopyPullback` takes a commuting square over a Kan
complex and asks its map to the path-space model of the homotopy fibre product to be a weak
equivalence, without a replacement. For squares whose two sides and base are Kan complexes, where
no replacement is needed, they are the same condition.

## Main results

* `SharedLemmasB.isHomotopyPullback_iff`.
-/

universe u

open CategoryTheory

namespace SharedLemmasB

variable {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
  {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- **The two notions of a homotopy pullback square agree** over Kan complexes: a commuting square
is a homotopy pullback for the one exactly when it is for the other. -/
theorem isHomotopyPullback_iff (w : a ≫ f = b ≫ g) :
    Canon.IsHomotopyPullback a b w ↔ HigherCat.IsHomotopyPullback a b f g := by
  refine ⟨HigherCat.Bridge.isHomotopyPullback_of_canon, fun h => ?_⟩
  have := HigherCat.Bridge.isIso_fibreProductComparison f g
  have hl := (HigherCat.isHomotopyPullback_iff w).1 h
  rw [← HigherCat.Bridge.lift_fibreProductComparison a b w] at hl
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
    ((HigherCat.isWeakEquivalence_of_isIso _).of_comp_right hl)

end SharedLemmasB

import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Degrees for t-structures on homotopy categories

Let the objects of degrees at most zero for a t-structure on the homotopy category of a stable
infinity-category be those of a class `P`.  Then the objects of degrees at most `n` are the shifts
of members of `P`, and those of degrees at least zero are right orthogonal to the suspensions of
members of `P`.

## Main results

* `SatakeTheory.MainEquivalence.mem_connectiveFrom_iff`
* `SatakeTheory.MainEquivalence.mem_rightOrthogonal_iff`
-/

universe u

open CategoryTheory Triangulated Simplicial SSet InfinityCat

namespace SatakeTheory.MainEquivalence

variable {C : SSet.{u}} {hC : IsStableCategory C} {t : TStructure (StableHomotopy hC)}
  {P : Set (C _⦋0⦌)} (ht : ∀ X : StableHomotopy hC, t.le 0 X ↔ X.as.as ∈ P)
  {X : StableHomotopy hC}

include ht

/-- The objects of degrees at most `n`. -/
theorem mem_connectiveFrom_iff {n : ℤ} : X.as.as ∈ connectiveFrom C P (-n) ↔ t.le n X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain rfl : P = {x | t.le 0 (hoObj x : hoFunctor.obj C)} := Set.ext fun x => (ht ⟨⟨x⟩⟩).symm
  rw [connectiveFrom_neg_le_eq (suspensionShiftIso hC) hC t n]
  exact Iff.rfl

/-- The objects of degrees at least zero. -/
theorem mem_rightOrthogonal_iff : X.as.as ∈ rightOrthogonal C P ↔ t.ge 0 X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain rfl : P = {x | t.le 0 (hoObj x : hoFunctor.obj C)} := Set.ext fun x => (ht ⟨⟨x⟩⟩).symm
  rw [rightOrthogonal_le_eq (suspensionShiftIso hC) hC t]
  exact Iff.rfl

end SatakeTheory.MainEquivalence

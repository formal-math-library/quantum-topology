import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.SatakeTheory.EventuallyCoconnective

/-!
# Degrees in a stable infinity-category and in its homotopy category

Let the connective objects of a stable infinity-category be those of degrees at most zero for a
t-structure on its triangulated homotopy category.  Then an object is eventually coconnective if and
only if it has degrees at least `n` for some `n`.

## Main results

* `SatakeTheory.MainEquivalence.isEventuallyCoconnective_iff`
-/

universe u

open CategoryTheory SSet Simplicial Pretriangulated Triangulated InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {C : SSet.{u}} {hC : IsStableCategory C} {t : TStructure (StableHomotopy hC)}
  {P : Set (C _⦋0⦌)}

/-- **Eventually coconnective objects** are those of degrees at least `n` for some `n`. -/
theorem isEventuallyCoconnective_iff (ht : ∀ X : StableHomotopy hC, t.le 0 X ↔ X.as.as ∈ P)
    {X : StableHomotopy hC} : IsEventuallyCoconnective P X.as.as ↔ ∃ n, t.ge n X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain rfl : P = {x | t.le 0 (hoObj x : hoFunctor.obj C)} := Set.ext fun x => (ht ⟨⟨x⟩⟩).symm
  have h (n : ℤ) : X.as.as ∈ coconnectiveUpTo C (rightOrthogonal C
      {x | t.le 0 (hoObj x : hoFunctor.obj C)}) (-n) ↔ t.ge n X := by
    rw [rightOrthogonal_le_eq (suspensionShiftIso hC) hC t,
      coconnectiveUpTo_neg_ge_eq (suspensionShiftIso hC) hC t n]
    exact Iff.rfl
  refine ⟨fun ⟨n, hn⟩ => ⟨-n, (h _).1 (by rwa [neg_neg])⟩, fun ⟨n, hn⟩ => ⟨(-n).toNat, ?_⟩⟩
  have := (h (-(-n).toNat)).2 (t.ge_antitone (by lia) _ hn)
  rwa [neg_neg] at this

end SatakeTheory.MainEquivalence

end

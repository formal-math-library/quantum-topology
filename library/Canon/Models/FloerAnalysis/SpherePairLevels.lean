/-
The points that filter the hat complex of the sphere diagram with two basepoints.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairRegions

/-!
# Filtering points on the sphere diagram

A point in each bigon filters the hat complex of `SpherePair.diagram`; a point in one bigon alone
does not.

## Main results

* `FloerAnalysis.SpherePair.vanishesOnPeriodic_bigonPoints`,
  `FloerAnalysis.SpherePair.not_vanishesOnPeriodic_singleton`: which points filter.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.SpherePair

/-- A point in each bigon filters the hat complex. -/
theorem vanishesOnPeriodic_bigonPoints : diagram.VanishesOnPeriodic bigonPoints := by
  intro P hP
  rw [circleSet_lower, circleSet_upper] at hP
  classical
  refine (Finset.sum_pair (f := (P : OnePoint ℂ → ℤ)) (a := regionMark 1) (b := regionMark 2)
    (fun h => ?_)).trans (add_eq_zero_of_isPeriodicDomain hP)
  have h' := congrArg bigonDifference h
  rw [bigonDifference_regionMark, bigonDifference_regionMark] at h'
  simp at h'

/-- A point in one bigon alone does not filter. -/
theorem not_vanishesOnPeriodic_singleton :
    ¬ diagram.VanishesOnPeriodic {regionMark 1} := fun h => by
  have h1 := h bigonDifference (by
    rw [circleSet_lower, circleSet_upper]; exact isPeriodicDomain_bigonDifference)
  have h2 := ((Finset.sum_singleton (fun p => bigonDifference p) (regionMark 1)).symm.trans h1)
  rw [bigonDifference_regionMark] at h2
  simp at h2

/-- No point filters trivially. -/
theorem vanishesOnPeriodic_empty : diagram.VanishesOnPeriodic ∅ := fun _ _ => rfl

end FloerAnalysis.SpherePair

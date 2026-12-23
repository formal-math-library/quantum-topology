/-
The closed half-plane with three marked points of its boundary line, as a marked surface.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Lemmas.Skein.TwoArcsClass
import Canon.Skein.MarkedSurface

/-!
# The half-plane with three marked points as a marked surface

The closed half-plane, with its standard orientation and the three marked points `(0, -10)`,
`(0, -8)`, `(0, 9)` of `Skein.TwoArcsClass.threeMarks` on its boundary line, is a marked surface:
there are finitely many marked points, and they lie on the boundary.

## Main definitions

* `Skein.TwoArcsClass.threeMarkedHalfPlane`: this marked surface.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.TwoArcsClass

open HalfPlaneBand HalfPlaneCrossing

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- There are three marked points: the set of the marked points is finite. -/
theorem finite_threeMarks : threeMarks.Finite := by
  refine Set.Finite.subset (s := {pt 0 (-10), pt 0 (-8), pt 0 9}) (Set.toFinite _) fun x hx => ?_
  rw [eq_pt x, hx.1]
  rcases hx.2 with h | h | h <;> simp [h]

/-- The three marked points lie on the boundary of the half-plane. -/
theorem threeMarks_subset_boundary :
    threeMarks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro x hx
  rw [eq_pt x, pt_mem_boundary_iff, hx.1]

/-- The closed half-plane with its standard orientation and the three marked points `(0, -10)`,
`(0, -8)`, `(0, 9)` of its boundary line, as a marked surface. -/
noncomputable abbrev threeMarkedHalfPlane :
    Skein.MarkedSurface (EuclideanHalfSpace 2) threeMarks :=
  ⟨halfPlaneOrientation, finite_threeMarks, threeMarks_subset_boundary⟩

end Skein.TwoArcsClass

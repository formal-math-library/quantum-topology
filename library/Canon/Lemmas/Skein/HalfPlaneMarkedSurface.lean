/-
The closed half-plane with marked points of its boundary line, as a marked surface.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Skein.MarkedSurface

/-!
# The closed half-plane as a marked surface

The closed half-plane with the orientation `Skein.halfPlaneOrientation` is a marked surface for
every finite set of points of its boundary line.

## Main definitions

* `Skein.HalfPlaneBand.halfPlaneMarkedSurface`: this marked surface.
* `Skein.HalfPlaneBand.unmarkedHalfPlane`, `Skein.HalfPlaneBand.pairMarkedHalfPlane`: the cases
  without marked points and with the two marked points `(0, -1)` and `(0, 1)`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBand

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- The closed half-plane with its standard orientation and a finite set of marked points of the
boundary line, as a marked surface. -/
noncomputable abbrev halfPlaneMarkedSurface {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite)
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    MarkedSurface (EuclideanHalfSpace 2) B :=
  ⟨halfPlaneOrientation, hfin, hB⟩

/-- The closed half-plane without marked points, as a marked surface. -/
noncomputable abbrev unmarkedHalfPlane :
    MarkedSurface (EuclideanHalfSpace 2) (∅ : Set (EuclideanHalfSpace 2)) :=
  halfPlaneMarkedSurface finite_empty (empty_subset _)

/-- The two points `(0, -1)` and `(0, 1)` lie on the boundary of the half-plane. -/
theorem markedPair_subset_boundary :
    markedPair ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rintro x (rfl | rfl) <;> exact pt_mem_boundary_iff.2 le_rfl

/-- The closed half-plane with the two marked points `(0, -1)` and `(0, 1)`, as a marked
surface. -/
noncomputable abbrev pairMarkedHalfPlane : MarkedSurface (EuclideanHalfSpace 2) markedPair :=
  halfPlaneMarkedSurface (toFinite ({pt 0 (-1), pt 0 1} : Set _)) markedPair_subset_boundary

end Skein.HalfPlaneBand

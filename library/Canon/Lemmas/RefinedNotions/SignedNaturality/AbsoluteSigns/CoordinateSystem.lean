/-
The absolute orientations of discs are a coordinate system.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns

/-!
# The absolute orientations are a coordinate system

The rigid frames of the absolute orientations are coordinate frames of the two tori.

## Main results

* `RefinedNotions.SignedNaturality.isCoordinateSystem_discOrientation`: the statement.
-/

open HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs

namespace RefinedNotions.SignedNaturality

/-- **The absolute orientations of discs** are a coordinate system. -/
theorem isCoordinateSystem_discOrientation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsSmoothFamily a)
    (hb : IsSmoothFamily b) (hab : Crosses a b) :
    IsCoordinateSystem (discOrientation ha hb hab) :=
  isCoordinateSystem_orientationOfSigns _ _ _
    ((nonempty_lowerFrame ha hb hab).some.isCoordinateFrame ha.1 ha.2)
    ((nonempty_upperFrame ha hb hab).some.isCoordinateFrame hb.1 hb.2)

end RefinedNotions.SignedNaturality

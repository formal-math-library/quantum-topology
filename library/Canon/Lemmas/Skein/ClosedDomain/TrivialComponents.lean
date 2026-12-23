/-
The class of a curve of a surface that bounds a smooth disc.
-/
import Canon.Lemmas.Skein.ClosedDomain.DiscComponents
import Canon.Lemmas.Surface.SmoothCurveTopology

/-!
# Curves that bound discs

In the skein algebra of an oriented surface a subset that bounds a smooth disc has the class
`-(A² + A⁻²)`.

## Main results

* `Skein.curveClass_of_boundsSmoothDisk`: the class of a curve that bounds a smooth disc.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A curve that bounds a smooth disc.**  In the skein algebra of an oriented surface the class
of a curve that bounds a smooth disc is `-(A² + A⁻²)` times the unit. -/
theorem curveClass_of_boundsSmoothDisk (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {C : Set S} (hC : BoundsSmoothDisk C) :
    curveClass o R A C =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation o) R A)) :=
  curveClass_eq_of_boundsSmoothDisk o R A hC.isSmoothSimpleClosedCurve hC

end Skein

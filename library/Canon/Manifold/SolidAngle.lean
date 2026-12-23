/-
The normalised solid angle form on punctured three-space.
-/
import Canon.Manifold.HodgeStar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The solid angle form

Let `ν` be the two-form on the unit sphere of `ℝ³` which is invariant under rotations and has
total integral one, the sphere being oriented as the boundary of the unit ball; it is the area
form divided by the area `4π`.  Its pull-back to `ℝ³` without the origin by the radial projection
`y ↦ y / ‖y‖` is the solid angle form

`(u, v) ↦ det (y, u, v) / (4π ‖y‖³)`.

Working with this form spares the manifold structure of the sphere: the pull-back of `ν` by a map
`g / ‖g‖`, for a map `g` without zeros, is the pull-back of the solid angle form by `g`.

## Main definition

* `Manifold.solidAngleForm y`: the value of the solid angle form at `y`.
-/

open Module

noncomputable section

namespace Manifold

/-- The determinant form of `ℝ³`, with value one on the standard basis. -/
def spaceVolume : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeFormL rfl

/-- The solid angle form of punctured three-space, normalised to total solid angle one: at a
point `y ≠ 0` its value on `(u, v)` is `det (y, u, v) / (4π ‖y‖³)`.  It is the pull-back by
`y ↦ y / ‖y‖` of the rotation-invariant two-form of total integral one on the unit sphere.

See more: standard textbooks
Convention: the sphere is oriented with the outward normal first; the form is meant away from the origin, and at the origin it takes the value zero. -/
def solidAngleForm (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  (4 * Real.pi * ‖y‖ ^ 3)⁻¹ • spaceVolume.curryLeft y

end Manifold

/-
The standard contact form of the three-sphere in coordinates of negative orientation.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tilted form of the three-sphere

The form `y₀ dy₂ - y₂ dy₀ + y₁ dy₃ - y₃ dy₁` on four-space and its restriction to the sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3.TiltedForm

/-- Euclidean four-space. -/
abbrev Space4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate one-form of four-space. -/
noncomputable def coordForm (i : Fin 4) : Space4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Space4 ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The one-form `y₀ dy₂ - y₂ dy₀ + y₁ dy₃ - y₃ dy₁`. -/
noncomputable def ambientTilted : Space4 → Space4 [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
  (EuclideanSpace.proj (0 : Fin 4) : Space4 →L[ℝ] ℝ).smulRight (coordForm 2) y -
    (EuclideanSpace.proj (2 : Fin 4) : Space4 →L[ℝ] ℝ).smulRight (coordForm 0) y +
    (EuclideanSpace.proj (1 : Fin 4) : Space4 →L[ℝ] ℝ).smulRight (coordForm 3) y -
    (EuclideanSpace.proj (3 : Fin 4) : Space4 →L[ℝ] ℝ).smulRight (coordForm 1) y

/-- Its restriction to the sphere, the standard form in coordinates of negative orientation. -/
noncomputable def tiltedForm :
    (x : sphere (0 : Space4) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, Space4) (Subtype.val : sphere (0 : Space4) 1 → Space4) ambientTilted

end Manifold3.TiltedForm

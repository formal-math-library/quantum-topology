/-
The open book of the three-sphere with a great circle as binding and discs as pages.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Tactic

/-!
# The disc open book of the three-sphere

The standard one-form `y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂` of the three-sphere with its exterior
derivative, and the angle of `(y₂, y₃)`, whose level sets are the disc pages bounded by the great
circle `y₂ = y₃ = 0`, with the derivative of that angle.
-/

namespace Manifold3.ContactSanity

open scoped Manifold ContDiff
open Set Module Manifold

/-- Euclidean four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
abbrev S3 : Type := Metric.sphere (0 : E4) 1

/-- The coordinate one-form of four-space. -/
noncomputable def dy (i : Fin 4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The image in four-space of a tangent vector of the sphere. -/
noncomputable def img (x : S3) (v : TangentSpace (𝓡 3) x) : E4 :=
  mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x v

/-- The determinant of the point and the images of a basis. -/
noncomputable def frameDet (y a b c : E4) : ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![y, a, b, c]

/-- Positive bases have a positive determinant with the outward normal first. -/
theorem frameDet_pos {x : S3}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = (Manifold.sphereOrientation 3).toFun x) :
    0 < frameDet x (img x (b (finCongr finrank_euclideanSpace_fin.symm 0)))
      (img x (b (finCongr finrank_euclideanSpace_fin.symm 1)))
      (img x (b (finCongr finrank_euclideanSpace_fin.symm 2))) := by
  refine lt_of_lt_of_eq ((basis_orientation_eq_sphereOrientation_iff 3 x b).1 hb) ?_
  refine congrArg _ (funext fun j => ?_)
  fin_cases j <;> rfl

end Manifold3.ContactSanity

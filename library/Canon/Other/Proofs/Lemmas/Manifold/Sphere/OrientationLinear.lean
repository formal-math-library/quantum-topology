import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Orientations of maps of spheres that agree to first order with linear maps

A map of the sphere preserves the standard orientation at a point when, seen in the ambient
space, it has there the derivative of a linear map of positive determinant.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ}

/-- A map of the sphere preserves the standard orientations at `x` when a linear map of positive
determinant takes `x` to its value and restricts on tangent vectors to its differential. -/
theorem preservesOrientationAt_sphere_of_linear {f : UnitSphere n → UnitSphere n}
    {x : UnitSphere n} (hb : Function.Bijective (differential (𝓡 n) (𝓡 n) f x))
    (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : 0 < LinearMap.det A) (hx : A x.1 = (f x).1)
    (hv : ∀ v, differential (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) (f x)
        (differential (𝓡 n) (𝓡 n) f x v) =
      A (differential (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) x v)) :
    PreservesOrientationAt (ManifoldOrientation.sphere n) (ManifoldOrientation.sphere n) f x := by
  set D := (differential (𝓡 n) (𝓡 n) f x).toLinearMap
  have hcomp : (sphereNormalMap (f x)).toLinearMap ∘ₗ LinearMap.id.prodMap D =
      A ∘ₗ (sphereNormalMap x).toLinearMap := by
    refine LinearMap.ext fun p => ?_
    show p.1 • (f x).1 + _ = A (p.1 • x.1 + _)
    rw [map_add, map_smul, hx]
    exact congrArg _ (hv p.2)
  have h : PreservesOrientation ((sphereNormalMap (f x)).toLinearMap ∘ₗ LinearMap.id.prodMap D)
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (euclideanOrientation (n + 1)) := by
    rw [hcomp]
    exact (preservesOrientation_sphereNormalMap x).comp
      ((preservesOrientation_self_iff_det_pos A _).2 hA)
  have h1 := (preservesOrientation_sphereNormalMap (f x)).of_comp_left h
  refine (preservesOrientationAt_or_neg hb).resolve_right fun hn => ?_
  have h2 := (preservesOrientation_id realOrientation).prodMap
    (show PreservesOrientation D (sphereTangentOrientation x) (-sphereTangentOrientation (f x))
      from hn)
  rw [prodOrientation_neg_right] at h2
  exact absurd h2 h1.not_neg

end Canon

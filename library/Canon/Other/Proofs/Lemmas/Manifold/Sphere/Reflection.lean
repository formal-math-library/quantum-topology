import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reflections of spheres

An isometry of negative determinant restricts to a homeomorphism of the unit sphere that reverses
the standard orientation.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ}

/-- The restriction of a linear isometry to the unit sphere. -/
def sphereIsometryMap (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    UnitSphere n ≃ₜ UnitSphere n :=
  e.toHomeomorph.subtype fun v => by simp

theorem contMDiff_sphereIsometryMap
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereIsometryMap e) :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  ContMDiff.codRestrict_sphere
    (e.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere) _

/-- An isometry of negative determinant reverses the standard orientation of the sphere. -/
theorem isOrientationReversing_sphereIsometryMap
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (he : LinearMap.det e.toLinearEquiv.toLinearMap < 0) :
    IsOrientationReversing (ManifoldOrientation.sphere n) (ManifoldOrientation.sphere n)
      (sphereIsometryMap e) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro x
  set f := sphereIsometryMap e
  set D := differential (𝓡 n) (𝓡 n) f x
  let incl := fun y : UnitSphere n => differential (𝓡 n) (𝓡 (n + 1))
    (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) y
  have hι : ContMDiff (𝓡 n) (𝓡 (n + 1)) 1
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_coe_sphere
  have hv : ∀ v, incl (f x) (D v) = e (incl x v) := by
    intro v
    have h := mfderiv_comp x ((hι (f x)).mdifferentiableAt one_ne_zero)
      (((contMDiff_sphereIsometryMap e) x).mdifferentiableAt (by simp))
    have h' := mfderiv_comp x e.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      ((hι x).mdifferentiableAt one_ne_zero)
    rw [(e.toContinuousLinearEquiv.hasFDerivAt (x := x.1)).hasMFDerivAt.mfderiv] at h'
    exact (DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun h' v)
  have hcomp : (sphereNormalMap (f x)).toLinearMap ∘ₗ LinearMap.id.prodMap D.toLinearMap =
      e.toLinearEquiv.toLinearMap ∘ₗ (sphereNormalMap x).toLinearMap := by
    refine LinearMap.ext fun p => ?_
    show p.1 • (e x.1) + incl (f x) (D p.2) = e (p.1 • x.1 + incl x p.2)
    rw [map_add, map_smul, hv]
  have hneg := (preservesOrientation_or_neg (A := e.toLinearEquiv.toLinearMap)
    e.toLinearEquiv.bijective (euclideanOrientation (n + 1))
    (euclideanOrientation (n + 1))).resolve_left
      fun h => he.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 h)
  have h : PreservesOrientation
      ((sphereNormalMap (f x)).toLinearMap ∘ₗ LinearMap.id.prodMap D.toLinearMap)
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (-euclideanOrientation (n + 1)) := by
    rw [hcomp]
    exact (preservesOrientation_sphereNormalMap x).comp hneg
  have hS : PreservesOrientation (sphereNormalMap (f x)).toLinearMap
      (prodOrientation realOrientation (-sphereTangentOrientation (f x)))
      (-euclideanOrientation (n + 1)) := by
    rw [prodOrientation_neg_right]
    exact preservesOrientation_neg_iff.2 (preservesOrientation_sphereNormalMap (f x))
  have h1 := hS.of_comp_left h
  have hinj : Function.Injective D.toLinearMap := fun v w hvw => by
    have h2 : e (incl x v) = e (incl x w) := by
      rw [← hv, ← hv]
      exact congrArg _ hvw
    exact injective_mvfderiv_subtypeVal_sphere x (e.injective h2)
  have hb : Function.Bijective D.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine (preservesOrientation_or_neg hb (sphereTangentOrientation x)
    (-sphereTangentOrientation (f x))).resolve_right fun hn => ?_
  have h2 := (preservesOrientation_id realOrientation).prodMap hn
  rw [prodOrientation_neg_right] at h2
  exact absurd h2 h1.not_neg

/-- The sphere is oriented-homeomorphic to itself with the opposite orientation. -/
theorem exists_reversing_homeomorph_sphere :
    ∃ h : UnitSphere n ≃ₜ UnitSphere n,
      IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere n)
        (-ManifoldOrientation.sphere n) h := by
  let e := (ℝ ∙ EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))ᗮ.reflection
  have he : LinearMap.det e.toLinearEquiv.toLinearMap < 0 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  exact ⟨sphereIsometryMap e, isTopologicallyOrientationPreserving_of_mdifferentiable
    ((contMDiff_sphereIsometryMap e).mdifferentiable (by simp))
    (isOrientationReversing_sphereIsometryMap e he)⟩

end Canon

end

/-
Diffeomorphisms of space that keep the unit sphere, restricted to it.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall

/-!
# Diffeomorphisms of the unit sphere that come from space

A diffeomorphism of space that keeps the unit sphere restricts to it, and the restriction keeps the
orientation of the sphere if the diffeomorphism rests near the south pole.

## Main definitions and results

* `Links5.sphereRestrict`: the restriction.
* `Links5.isOrientationPreserving_sphereRestrict`: it keeps the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Module Canon
open SphereCurves (southPole)

noncomputable section

namespace Links5

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}

/-- The restriction to the unit sphere of a diffeomorphism of space that keeps the sphere. -/
def sphereRestrict (h : ∀ v, ‖Ψ v‖ = 1 ↔ ‖v‖ = 1) : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 :=
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hm : ∀ y : UnitSphere 2, Ψ.symm y ∈ sphere (0 : E3) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 ((h _).1 (by rw [Ψ.apply_symm_apply, norm_eq_of_mem_sphere]))
  { toFun := fun y => ⟨Ψ y, mem_sphere_zero_iff_norm.2 ((h _).2 (norm_eq_of_mem_sphere y))⟩
    invFun := fun y => ⟨Ψ.symm y, hm y⟩
    left_inv := fun y => Subtype.ext (Ψ.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (Ψ.apply_symm_apply _)
    contMDiff_toFun := (Ψ.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
    contMDiff_invFun := (Ψ.symm.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _ }

/-- The differential of the restriction, in space. -/
theorem sphereIncl_differential_sphereRestrict (h : ∀ v, ‖Ψ v‖ = 1 ↔ ‖v‖ = 1) (y : UnitSphere 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    sphereIncl (sphereRestrict h y) (differential (𝓡 2) (𝓡 2) (sphereRestrict h) y v) =
      fderiv ℝ Ψ y (sphereIncl y v) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) := contMDiff_coe_sphere
  have h1 := mfderiv_comp y ((hi _).mdifferentiableAt (by simp))
    (((sphereRestrict h).contMDiff y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp y (g := Ψ) ((Ψ.contMDiff _).mdifferentiableAt (by simp))
    ((hi y).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  exact ((DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v) :)

theorem coe_southPole : (southPole : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (-1) := by
  ext i
  fin_cases i <;> simp [southPole]

/-- The restriction keeps the orientation of the sphere if the diffeomorphism rests near the south
pole. -/
theorem isOrientationPreserving_sphereRestrict (h : ∀ v, ‖Ψ v‖ = 1 ↔ ‖v‖ = 1)
    (hs : ∀ᶠ v in 𝓝 (EuclideanSpace.single 2 (-1)), Ψ v = v) :
    IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2)
      (sphereRestrict h) := fun p => by
  have hev : sphereRestrict h =ᶠ[𝓝 southPole] id := by
    have hc : ContinuousAt (Subtype.val : UnitSphere 2 → E3) southPole :=
      continuous_subtype_val.continuousAt
    rw [← coe_southPole] at hs
    filter_upwards [hc.eventually hs] with y hy using Subtype.ext hy
  have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((sphereRestrict h).contMDiff.of_le (by simp)) y)
    (fun y _ => bijective_differential ((sphereRestrict h).isLocalDiffeomorph y) (by simp))
    (mem_univ southPole) ((preservesOrientationAt_id _).congr hev) (mem_univ p)

end Links5

end

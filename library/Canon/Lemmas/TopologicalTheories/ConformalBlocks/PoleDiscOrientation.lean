/-
The discs about the poles of the round sphere are positive.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The orientation of the discs about the poles

The discs about the two poles of the round sphere carry the orientation of the plane to that of the
sphere. So do their composites with maps of the plane that are holomorphic at `0` and fix it.

## Main results

* `FarTopology.PoleDiscs.preservesAt_poleDisc`: the discs are positive.
* `FarTopology.PoleDiscs.preservesAt_poleDisc_comp`: they stay so after a holomorphic map.
-/

open BordismB FarTopology.ConformalBlocks FarTopology.RoundSphere OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.PoleDiscs

/-- The coordinates of the plane carry its orientation to the standard one. -/
theorem preservesAt_planeCoordinate_symm (z : ℂ) :
    planeOrientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (fun w => planeCoordinate.symm w) z := by
  refine ⟨planeCoordinate.symm.toLinearEquiv, fun v => ?_, ?_⟩
  · have h : (fun w => planeCoordinate.symm w) =
        (planeCoordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap : ℂ → _) := rfl
    rw [h, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  · simp only [planeOrientation, Manifold.Orientation.euclidean, Manifold.Orientation.ofModel,
      Complex.orientation, ← Module.Basis.orientation_reindex]
    erw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex]
    congr 1
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    erw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply]
    apply planeCoordinate.injective
    simp [planeCoordinate, ← Complex.toBasis_orthonormalBasisOneI]
    refine (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).trans ?_
    rfl

/-- **The discs are positive.** -/
theorem preservesAt_poleDisc (σ : Sign) :
    planeOrientation.PreservesAt (ClosedOrientedManifold.sphere 2).orientation (poleDisc σ) 0 := by
  have h1 := preservesAt_poleInverse σ (planeCoordinate.symm 0)
  have h2 := preservesAt_planeCoordinate_symm 0
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v => poleInverse σ (planeCoordinate v))
      (planeCoordinate.symm 0) :=
    ((contMDiff_poleInverse σ).comp
      planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff).mdifferentiableAt (by simp)
  have h := Manifold.Orientation.PreservesAt.comp h1 h2 hd
    (planeCoordinate.symm.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞)
      (by simp))
  rw [show (fun v => poleInverse σ (planeCoordinate v)) ∘ planeCoordinate.symm =
    poleInverse σ from funext fun z => by simp] at h
  obtain ⟨A, hA, ho⟩ := h
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (univUnitBall : ℂ → ℂ) 0
      (ContinuousLinearMap.id ℝ ℂ) := hasFDerivAt_univUnitBall_zero.hasMFDerivAt
  have h0 : (univUnitBall : ℂ → ℂ) 0 = 0 := univUnitBall_apply_zero
  have hi : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) ((univUnitBall : ℂ → ℂ) 0) :=
    (contMDiff_poleInverse σ).mdifferentiableAt (by simp)
  have hd' : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc σ) 0 = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) 0 := by
    refine (mfderiv_comp (0 : ℂ) hi hm.mdifferentiableAt).trans ?_
    rw [hm.mfderiv, h0]
    exact ContinuousLinearMap.comp_id _
  refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun hd' v).symm, ?_⟩
  refine ho.trans ?_
  show _ = (ClosedOrientedManifold.sphere 2).orientation.toFun (poleDisc σ 0)
  rw [poleDisc, h0]
  rfl

/-- **The discs stay positive after a holomorphic map.** -/
theorem preservesAt_poleDisc_comp (σ : Sign) {f : ℂ → ℂ} {c : ℂ} (h0 : f 0 = 0)
    (hf : HasDerivAt f c 0) (hc : c ≠ 0) :
    planeOrientation.PreservesAt (ClosedOrientedManifold.sphere 2).orientation
      (fun z => poleDisc σ (f z)) 0 := by
  have hf' := hf.hasFDerivAt.restrictScalars ℝ
  refine Manifold.Orientation.PreservesAt.comp (g := poleDisc σ) (f := f)
    (h0.symm ▸ preservesAt_poleDisc σ) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((isLocalDiffeomorphAt_poleDisc σ _).contMDiffAt.mdifferentiableAt (by simp))
    hf'.differentiableAt.mdifferentiableAt
  rw [hf'.fderiv]
  change 0 < LinearMap.det
    ((ContinuousLinearMap.toSpanSingleton ℂ c).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
  exact Complex.normSq_pos.2 (by simpa using hc)

end FarTopology.PoleDiscs

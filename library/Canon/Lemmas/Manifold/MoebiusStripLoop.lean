/-
The derivative of the projection of the plane onto the open Möbius strip along the core circle.
-/
import Canon.Lemmas.Manifold.MoebiusStrip
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The tangent loop of the open Möbius strip

The derivative of the projection of the plane onto the open Möbius strip carries the constant
frame of the plane along the core circle.  After one turn the frame has been reflected.

* `Manifold.MoebiusStrip.contMDiff_proj`: the projection is smooth.
* `Manifold.MoebiusStrip.tangentLoop`: the family `(t, v) ↦ (proj (t, 0), D proj v)`.
* `Manifold.MoebiusStrip.tangentLoop_zero`, `Manifold.MoebiusStrip.tangentLoop_one`: its two ends.
* `Manifold.MoebiusStrip.tangentLoop_snd_ne_zero`: it is injective on each tangent plane.
-/

open scoped Manifold Topology ContDiff
open Filter Set

noncomputable section

namespace Manifold.MoebiusStrip

/-- The projection of the plane onto the strip is smooth: in charts it is locally a glide. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ proj := fun q => by
  refine contMDiffAt_iff.2 ⟨continuous_proj.continuousAt, ?_⟩
  obtain ⟨n, hn⟩ := eventuallyEq_chart_proj (chart_mem_atlas (ℝ × ℝ) (proj q))
    (mem_chart_source (ℝ × ℝ) (proj q))
  simp only [mfld_simps]
  exact contDiffWithinAt_univ.2 ((contDiff_glide n).contDiffAt.congr_of_eventuallyEq hn)

/-- At the origin the derivative of the projection is the identity, read in the preferred chart
at the seam. -/
theorem mfderiv_proj_zero :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((0, 0) : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine HasMFDerivAt.mfderiv ⟨continuous_proj.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  rw [show proj ((0, 0) : ℝ × ℝ) = core 0 from rfl, chartAt_core_zero]
  change HasFDerivWithinAt (fun q : ℝ × ℝ => coordB (proj q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    univ ((0, 0) : ℝ × ℝ)
  rw [← glideDeriv_zero]
  refine ((hasFDerivAt_glide 0 _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show ((0, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' Ioo (-(1 / 2) : ℝ) (1 / 2) by simp)] with q hq
  exact (coordB_proj (m := 0) (by simpa using hq)).2

/-- The derivative of the projection at `(1, 0)` is that at the origin after the reflection
`(a, b) ↦ (a, -b)`. -/
theorem mfderiv_proj_one_apply (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((1, 0) : ℝ × ℝ) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((0, 0) : ℝ × ℝ) ((v.1, -v.2) : ℝ × ℝ) := by
  have hg : proj ∘ glide (-1) = proj := funext fun q =>
    (proj_eq_proj_iff.2 ⟨1, by simp [glide]⟩).symm
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (glide (-1)) ((0, 0) : ℝ × ℝ)
      (glideDeriv (-1)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_glide _ _)
  have h10 : glide (-1) ((0, 0) : ℝ × ℝ) = (1, 0) := by simp [glide]
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj (glide (-1) (0, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((1, 0) : ℝ × ℝ)) := by
    rw [h10]
    exact ((contMDiff_proj (1, 0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hp.comp _ hd).mfderiv
  rw [hg] at h
  rw [h]
  change _ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((1, 0) : ℝ × ℝ)
    (glideDeriv (-1) ((v.1, -v.2) : ℝ × ℝ))
  rw [glideDeriv_apply]
  simp

/-- **The tangent loop**: `(t, v)` goes to the image of the tangent vector `v` at `(t, 0)` under
the derivative of the projection. -/
def tangentLoop :
    C(unitInterval × (ℝ × ℝ), TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) :=
  ⟨fun p => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ⟨((p.1 : ℝ), 0), p.2⟩,
    (contMDiff_proj.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        (show Continuous fun p : unitInterval × (ℝ × ℝ) =>
          ((((p.1 : ℝ), 0), p.2) : ModelProd (ℝ × ℝ) (ℝ × ℝ)) by fun_prop))⟩

/-- The tangent loop starts at the inclusion of the tangent plane at the seam point. -/
theorem tangentLoop_zero (v : ℝ × ℝ) : tangentLoop (0, v) = ⟨core 0, v⟩ :=
  congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ =>
    (⟨core 0, A v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)) mfderiv_proj_zero

/-- The tangent loop ends at its start after the reflection `(a, b) ↦ (a, -b)`. -/
theorem tangentLoop_one (v : ℝ × ℝ) : tangentLoop (1, v) = tangentLoop (0, (v.1, -v.2)) := by
  change (⟨proj (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((1, 0) : ℝ × ℝ) v⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) =
    ⟨proj (0, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj ((0, 0) : ℝ × ℝ) ((v.1, -v.2) : ℝ × ℝ)⟩
  rw [mfderiv_proj_one_apply]
  exact congrArg
    (fun p => (⟨p, _⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)) (core_one : core 1 = core 0)

/-- The tangent loop sends a nonzero vector to a nonzero vector. -/
theorem tangentLoop_snd_ne_zero (t : unitInterval) {v : ℝ × ℝ} (hv : v ≠ 0) :
    (tangentLoop (t, v)).2 ≠ 0 := by
  obtain ⟨n, hn⟩ := eventuallyEq_chart_proj (chart_mem_atlas (ℝ × ℝ) (proj ((t : ℝ), 0)))
    (mem_chart_source (ℝ × ℝ) (proj ((t : ℝ), 0)))
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj (((t : ℝ), 0) : ℝ × ℝ)
      (glideDeriv n) := by
    refine ⟨continuous_proj.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, mfld_simps]
    exact hasFDerivWithinAt_univ.2 ((hasFDerivAt_glide n _).congr_of_eventuallyEq hn)
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) proj (((t : ℝ), 0) : ℝ × ℝ) v : ℝ × ℝ) ≠ 0
  rw [hd.mfderiv]
  change glideDeriv n v ≠ 0
  rw [glideDeriv_apply]
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact hv (Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left (zpow_ne_zero n (by norm_num))))

end Manifold.MoebiusStrip

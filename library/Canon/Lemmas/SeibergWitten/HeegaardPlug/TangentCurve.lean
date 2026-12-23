/-
The trajectories of a field that is tangent to a curve.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexQuotient
import Mathlib.Analysis.ODE.Gronwall

/-!
# A trajectory stays in a curve

Let `f` be a complex function on a three-manifold whose derivative is onto at a zero. So its zeros
near this point are a curve. A trajectory of a field that is tangent to this curve stays in it: the
derivative of `f` along the trajectory is bounded by a multiple of `f`.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.eventually_eq_zero`
-/

open Asymptotics Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function whose derivative is bounded by a multiple of its value stays zero. -/
private theorem eventually_eq_zero_of_norm_deriv_le {f f' : ℝ → ℂ} {t C : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, HasDerivAt f (f' s) s ∧ ‖f' s‖ ≤ C * ‖f s‖) (h0 : f t = 0) :
    ∀ᶠ s in 𝓝 t, f s = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hf
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs
  obtain hst | hst := le_total t s
  · have h2 {r : ℝ} (hr : r ∈ Icc t s) := h (y := r) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2, le_abs_self (s - t)])
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := t) (b := s)
      (fun r hr => (h2 hr).1.continuousAt.continuousWithinAt)
      (fun r hr => (h2 ⟨hr.1, hr.2.le⟩).1.hasDerivWithinAt) h0 (fun r hr => (h2 ⟨hr.1, hr.2.le⟩).2)
      s ⟨hst, le_rfl⟩
  · have h2 {r : ℝ} (hr : r ∈ Icc (-t) (-s)) := h (y := -r) (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1])]
      linarith [hr.2, neg_abs_le (s - t)])
    have h3 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := -t) (b := -s)
      (f := fun r => f (-r)) (f' := fun r => -f' (-r)) (K := C)
      (fun r hr => ((h2 hr).1.continuousAt.comp continuousAt_neg).continuousWithinAt)
      (fun r hr => (((h2 ⟨hr.1, hr.2.le⟩).1.scomp r (hasDerivAt_neg r)).congr_deriv
        (by simp)).hasDerivWithinAt)
      (by simpa using h0) (fun r hr => by simpa using (h2 ⟨hr.1, hr.2.le⟩).2)
      (-s) ⟨by linarith, le_rfl⟩
    simpa using h3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A trajectory stays in a curve** to which the field is tangent: the zeros of a function with a
derivative that is onto. -/
theorem ExactField.IsTrajectory.eventually_eq_zero [T2Space M] [CompactSpace M] {F : ExactField o}
    {γ : ℝ → M} (hγ : F.IsTrajectory γ) {f : M → ℂ} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (γ t), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y)
    (hs : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ t))) (h0 : f (γ t) = 0)
    (h : ∀ᶠ y in 𝓝 (γ t), f y = 0 →
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f y (F.vector (F.field y) y)) = 0) :
    ∀ᶠ s in 𝓝 t, f (γ s) = 0 := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq hf
  have hc : Tendsto γ (𝓝 t) (𝓝 (γ t)) := hγ.continuous.continuousAt
  let H (y : M) : ℂ := ∑ k, F.field y k • frameDeriv F.frame k g y
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ H := by
    refine contMDiff_finsetSum fun k _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.contMDiff.comp
      F.contMDiff).smul (contMDiff_frameDeriv (contMDiffOn_univ.1 (F.isFrame.contMDiffOn k)) hg)
  have h1 (y : M) : H y = (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y (F.vector (F.field y) y)) := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y
    refine .trans ?_ (map_sum L (fun k => F.field y k • (show EuclideanSpace ℝ (Fin 3) from
      F.frame k y)) Finset.univ).symm
    exact Finset.sum_congr rfl fun k _ => (map_smul L _ _).symm
  have h2 : ∀ᶠ y in 𝓝 (γ t), g y = 0 → H y = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hgf, h] with y hy hy' hy0
    rw [h1, EventuallyEq.mfderiv_eq hy]
    exact hy' (hy.self_of_nhds ▸ hy0)
  have h3 : H =O[𝓝 (γ t)] g := by
    let φ := extChartAt (𝓡 3) (γ t)
    have e1 := hasStrictFDerivAt_of_contMDiffAt (hg (γ t))
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt
    have e2 := hasStrictFDerivAt_of_contMDiffAt (hH (γ t))
      (hH.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hgf.mfderiv_eq] at hs
    obtain ⟨b, hb, hb0, hbG⟩ := exists_tendsto_isBigO e1 hs (by
      rw [Function.comp_apply, extChartAt_to_inv, hgf.self_of_nhds, h0])
    have e3 : (H ∘ φ.symm) =O[𝓝 (φ (γ t))] (g ∘ φ.symm) := by
      have e4 := (e2.isBigO_sub.comp_tendsto (tendsto_id.prodMk_nhds hb)).trans hbG
      refine e4.congr' ?_ .rfl
      filter_upwards [hb0, (hb.eventually ((continuousAt_extChartAt_symm (γ t)).eventually
        (by simpa using h2)))] with a ha ha'
      simp only [Function.comp_apply, id, φ] at ha ha' ⊢
      rw [ha' ha, sub_zero]
    refine (e3.comp_tendsto (continuousAt_extChartAt (γ t))).congr' ?_ ?_ <;>
    · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) (γ t)] with y hy
      simp only [φ, Function.comp_apply, (extChartAt (𝓡 3) (γ t)).left_inv hy]
  obtain ⟨C, hC⟩ := h3.bound
  refine (eventually_eq_zero_of_norm_deriv_le (f := fun s => g (γ s)) (f' := fun s => H (γ s))
    (C := C) ?_ (by simpa [hgf.self_of_nhds] using h0)).mp ?_
  · filter_upwards [hc.eventually hC] with s hs
    refine ⟨?_, hs⟩
    rw [h1]
    exact hγ.hasDerivAt (hg.mdifferentiableAt (by simp))
  · filter_upwards [hc.eventually hgf] with s hs h3
    rw [← hs, h3]

end SeibergWitten.HeegaardPlug

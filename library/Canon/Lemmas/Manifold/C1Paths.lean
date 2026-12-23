/-
Derivatives of the coordinates of two paths in moving charts.
-/
import Canon.Lemmas.Manifold.C1Limit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two paths in moving coordinates

Coordinates `Φ t` which vary continuously in `t` with their first derivatives need not be
differentiable in `t`, and no more are the coordinates of a path.  The difference of the coordinates
of two paths is so where the paths meet (`Manifold.TendstoC1At.hasDerivAt_sub`).
-/

open Set Filter Function Topology
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Two paths through a point in moving coordinates.**  If the maps `Φ t` converge to `Φ t₀` with
their tangent maps, then the difference of the coordinates of two paths which meet at `t₀` has a
derivative there, whether `Φ` is differentiable in `t` or not. -/
theorem TendstoC1At.hasDerivAt_sub {Φ : ℝ → X → W} {t₀ : ℝ} {x₀ : X} {x y : ℝ → X}
    (h : TendstoC1At 𝓘(ℝ, E) 𝓘(ℝ, W) (𝓝 t₀) Φ (Φ t₀) x₀) (hx₀ : x t₀ = x₀) (hy₀ : y t₀ = x₀)
    (hx : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) x t₀) (hy : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t₀) :
    HasDerivAt (fun t => Φ t (x t) - Φ t (y t))
      ((show E →L[ℝ] W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (Φ t₀) x₀)
        ((show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) x t₀) 1 -
          (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t₀) 1)) t₀ := by
  set α := extChartAt 𝓘(ℝ, E) x₀
  set D : E →L[ℝ] W := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (Φ t₀) x₀
  have hpath (z : ℝ → X) (hz₀ : z t₀ = x₀) (hz : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) z t₀) :
      HasDerivAt (α ∘ z) ((show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) z t₀) 1) t₀ ∧
        ∀ᶠ t in 𝓝 t₀, z t ∈ α.source := by
    subst hz₀
    refine ⟨?_, hz.continuousAt.eventually (extChartAt_source_mem_nhds _)⟩
    have h2 := hz.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq] at h2
    have h3 : HasFDerivAt (α ∘ z) (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) z t₀) t₀ :=
      hasFDerivWithinAt_univ.1 h2
    exact h3.hasDerivAt
  obtain ⟨hxd, hxs⟩ := hpath x hx₀ hx
  obtain ⟨hyd, hys⟩ := hpath y hy₀ hy
  set w : E := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) x t₀) 1 -
    (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t₀) 1
  have hsub : HasDerivAt (fun t => α (x t) - α (y t)) w t₀ := HasDerivAt.sub hxd hyd
  have hlin : HasDerivAt (fun t => D (α (x t) - α (y t))) (D w) t₀ :=
    D.hasFDerivAt.comp_hasDerivAt t₀ hsub
  rw [hasDerivAt_iff_isLittleO] at hlin hsub ⊢
  simp only [hx₀, hy₀, sub_self, map_zero, sub_zero] at hlin hsub ⊢
  have hO : (fun t => α (x t) - α (y t)) =O[𝓝 t₀] fun t => t - t₀ := by
    have h1 : (fun t => (t - t₀) • w) =O[𝓝 t₀] fun t => t - t₀ :=
      Asymptotics.IsBigO.of_bound ‖w‖ (Eventually.of_forall fun t => by
        rw [norm_smul, mul_comm])
    simpa using hsub.isBigO.add h1
  have hdiff : (fun t => Φ t (x t) - Φ t (y t) - D (α (x t) - α (y t))) =o[𝓝 t₀]
      fun t => t - t₀ := by
    refine Asymptotics.IsLittleO.trans_isBigO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_) hO
    obtain ⟨r, hr, hr0⟩ := ((h.eventually_norm_fderivWithin_sub_le hε).and
      self_mem_nhdsWithin).exists
    have hball : Metric.closedBall (α x₀) r ∈ 𝓝 (α x₀) := Metric.closedBall_mem_nhds _ hr0
    filter_upwards [hr, hxd.continuousAt.preimage_mem_nhds (t := Metric.closedBall (α x₀) r)
        (by rwa [comp_apply, hx₀]),
      hyd.continuousAt.preimage_mem_nhds (t := Metric.closedBall (α x₀) r)
        (by rwa [comp_apply, hy₀]), hxs, hys] with t ht hxt hyt hxt' hyt'
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := extChartAt 𝓘(ℝ, W) (Φ t₀ x₀) ∘ Φ t ∘ α.symm) (φ := D) (C := ε)
      (fun z hz => (ht z ⟨hz, by simp⟩).1.mono fun _ _ => by simp)
      (fun z hz => (ht z ⟨hz, by simp⟩).2) (convex_closedBall (α x₀) r) hyt hxt
    simpa [α.left_inv hxt', α.left_inv hyt', chartAt_self_eq] using hmv
  refine (hdiff.add hlin).congr_left fun t => ?_
  abel

end Manifold

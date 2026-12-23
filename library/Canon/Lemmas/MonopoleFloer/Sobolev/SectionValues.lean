/-
Convergence in the second order is uniform convergence.
-/
import Canon.Lemmas.MonopoleFloer.Sobolev.CoclosedGauge

/-!
# Values of sections

The values of sections over a closed three-manifold are bounded by the second order of the scale.
So paths of sections which converge there, locally uniformly in the time, converge locally uniformly
on the cylinder.

## Main results

* `MonopoleFloer.exists_valueMap`: the values.
* `MonopoleFloer.tendsto_meanPhase`: the primitives of the means of locally uniform limits.
-/

open scoped Manifold ContDiff Topology Uniformity
open Set Manifold MeasureTheory UniformSpace Module Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- **The values of sections** are continuous in the second order. -/
theorem exists_valueMap [T2Space Y] [ConnectedSpace Y]
    {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T} (h : IsJetScale hT) :
    ∃ L : Y → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] SpinorPair,
      (∀ y v, L y (hT.embed 2 v) = v y) ∧
      ∀ {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
        {x : ℝ → Completion (FrameFields e.isFrame SpinorPair)}, Continuous x →
          (∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (x t))) →
            TendstoLocallyUniformly (fun n (p : ℝ × Y) => v n p.1 p.2) (fun p => L p.2 (x p.1))
              atTop := by
  let E (y : Y) : FrameFields e.isFrame SpinorPair →ₗ[ℝ] SpinorPair :=
    { toFun := fun v => v y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨C, hC0, hC⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := SpinorPair)
    e.isFrame finrank_euclideanSpace_fin
  obtain ⟨B, hB⟩ := h.exists_jetNorm_le 2
  have h0 (y : Y) (v) : ‖E y v‖ ≤ C * |B| * ‖hT.embed 2 v‖ :=
    (hC _ v.contMDiff y).trans ((mul_le_mul_of_nonneg_left ((hB v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))) hC0).trans_eq
        (mul_assoc _ _ _).symm)
  have h1 (y : Y) (v) : (E y).extendOfNorm (hT.embed 2) (hT.embed 2 v) = v y :=
    LinearMap.extendOfNorm_eq (hT.denseRange_embed 2) ⟨_, h0 y⟩ v
  refine ⟨fun y => (E y).extendOfNorm (hT.embed 2), h1, fun {v x} hx hv => ?_⟩
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun p => ?_
  have h2 : Tendsto (fun q : ℕ × ℝ × Y => ‖x q.2.1 - hT.embed 2 (v q.1 q.2.1)‖) (atTop ×ˢ 𝓝 p)
      (𝓝 0) := by
    have h3 : Tendsto (fun q : ℕ × ℝ × Y => (q.1, q.2.1)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 p.1) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto p).comp tendsto_snd)
    simpa using ((((hx.tendsto p.1).comp tendsto_snd).comp h3).sub ((hv p.1).comp h3)).norm
  refine tendsto_uniformity_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun q => ?_) (by simpa using h2.const_mul (C * |B|)))
  beta_reduce
  rw [dist_eq_norm, ← h1, ← map_sub]
  exact LinearMap.norm_extendOfNorm_apply_le (hT.denseRange_embed 2) _ (h0 _) _

/-- The primitives of the means converge with the functions. -/
theorem tendsto_meanPhase {c : ℕ → ℝ → Y → ℝ} (hc : ∀ n, Continuous fun p : ℝ × Y => c n p.1 p.2)
    {c₀ : ℝ → Y → ℝ}
    (h : TendstoLocallyUniformly (fun n (p : ℝ × Y) => c n p.1 p.2) (fun p => c₀ p.1 p.2) atTop) :
    Continuous (meanPhase e c₀) ∧ ∀ t, Tendsto (fun p : ℕ × ℝ => meanPhase e (c p.1) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (meanPhase e c₀ t)) := by
  have hfin := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have hc₀ : Continuous fun p : ℝ × Y => c₀ p.1 p.2 := h.continuous (.of_forall hc)
  have h1 {f : ℝ → Y → ℝ} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (a b : ℝ) :
      IntervalIntegrable (fun t => ∫ y, f t y ∂frameVolume e.toFun) volume a b :=
    (continuous_integral_frameVolume e.isFrame hf).intervalIntegrable a b
  have h2 : Continuous (meanPhase e c₀) :=
    continuous_const.mul (intervalIntegral.continuous_primitive (h1 hc₀) 0)
  refine ⟨h2, fun t => ?_⟩
  set V := (frameVolume e.toFun).real univ
  suffices h3 : Tendsto (fun p : ℕ × ℝ => meanPhase e (c p.1) p.2 - meanPhase e c₀ p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 0) by
    simpa using h3.add ((h2.tendsto t).comp tendsto_snd)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (|(2 * V)⁻¹| * (V * (|t| + 1)) + 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hδ : 0 < δ := by positivity
  have h3 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      ((isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).prod (isCompact_univ (X := Y)))).1
      h.tendstoLocallyUniformlyOn) δ hδ
  have h4 : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
    continuous_abs.continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [h3.prod_mk h4] with p hp
  have h5 (r : ℝ) (hr : r ∈ uIoc 0 p.2) : ‖∫ y, c p.1 r y ∂frameVolume e.toFun -
      ∫ y, c₀ r y ∂frameVolume e.toFun‖ ≤ V * δ := by
    have h6 : r ∈ Icc (-(|t| + 1)) (|t| + 1) := by
      have h7 := abs_le.1 hp.2.le
      rcases mem_uIoc.1 hr with h8 | h8 <;> exact ⟨by linarith [h8.1, abs_nonneg t], by
        linarith [h8.2, abs_nonneg t]⟩
    have h9 : Continuous (c p.1 r) := (hc p.1).comp (Continuous.prodMk_right r)
    have h10 : Continuous (c₀ r) := hc₀.comp (Continuous.prodMk_right r)
    rw [← integral_sub (integrable_frameVolume e.isFrame h9) (integrable_frameVolume e.isFrame h10),
      mul_comm]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
    rw [← dist_eq_norm, dist_comm]
    exact (hp.1 (r, y) ⟨h6, mem_univ y⟩).le
  have h6 := intervalIntegral.norm_integral_le_of_norm_le_const h5
  rw [dist_zero_right, meanPhase, meanPhase, ← mul_sub, ← intervalIntegral.integral_sub
    (h1 (hc p.1) _ _) (h1 hc₀ _ _), norm_mul, Real.norm_eq_abs]
  rw [sub_zero] at h6
  calc _ ≤ |(2 * V)⁻¹| * (V * δ * (|t| + 1)) := by
        gcongr
        exact h6.trans (by gcongr; exact hp.2.le)
    _ < ε := by
        have h7 : δ * (|(2 * V)⁻¹| * (V * (|t| + 1)) + 1) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith

end MonopoleFloer

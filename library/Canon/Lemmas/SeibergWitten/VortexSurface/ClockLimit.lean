/-
The mean of the curvature of paths that converge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# Clocks of paths that converge

The clock of a path of pairs is the mean of its curvature against a one-form, with a weight of
compact support in time.  It converges if the path converges up to gauge transformations.

## Main result

* `SeibergWitten.VortexSurface.tendsto_curvatureMean`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Clocks converge** with the paths. -/
theorem tendsto_curvatureMean
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {b : ℝ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b) {η : Y → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (h : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) w) :
    Tendsto (fun n => curvatureMean he u b η (z n)) atTop (𝓝 (curvatureMean he u b η w)) := by
  have hG (n : ℕ) : IsSmoothFamily fun t => gaugeField he u (g n) (z n t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm (e := e) he
  -- the field of the clock is bounded in the mean
  have h1 : Continuous fun p : ℝ × Y => ‖clockField he b η p.1 p.2‖ := by
    simp only [clockField, WithLp.norm_toLp_fst]
    exact (((hb.comp continuous_fst).const_mul 2).smul (continuous_imQ.comp
      ((Manifold.FrameHodge.contMDiff_frameCurl_pi he hη).continuous.comp continuous_snd))).norm
  have h2 : Integrable (fun p : ℝ × Y => ‖clockField he b η p.1 p.2‖)
      (volume.prod (frameVolume e)) := by
    have := isFiniteMeasure_frameVolume he
    refine h1.integrable_of_hasCompactSupport (.intro (hbc.isCompact.prod isCompact_univ)
      fun p hp => ?_)
    have h2 : b p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩
    simp [clockField, h2]
  set M := ∫ p : ℝ × Y, ‖clockField he b η p.1 p.2‖ ∂(volume.prod (frameVolume e))
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall 0
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [h.eventually_fieldNorm_le he hG hw (mem_univ (-|R|)) (mem_univ (|R| + 1))
    (by linarith [abs_nonneg R]) 2 (ε := δ / (C + 1) / (M + 1)) (by positivity)] with n hn
  rw [← curvatureMean_gaugeField hu hu0 (hg n) b η (hz n), Real.dist_eq,
    curvatureMean_sub he hu hu0 hb hbc hη hw (hG n) (V := fun t y => WithLp.toLp 2
      ((1 / 2 : ℝ) • imQ ((gaugeField he u (g n) (z n t)).1 y - (w t).1 y), 0)) fun t y => ?_]
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (h2.mul_const (δ / (M + 1)))
      (.of_forall fun p => (norm_inner_le_norm _ _).trans ?_)).trans_lt ?_
    · by_cases hp : b p.1 = 0
      · simp [clockField, hp]
      have h3 := hR (subset_tsupport b hp)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
      have h4 := abs_le.1 (h3.trans (le_abs_self R))
      have h5 := (hC' _ (isSmoothField_sub (isSmoothField_slice (hG n) p.1)
        (isSmoothField_slice hw p.1)) p.2).1.trans
          (mul_le_mul_of_nonneg_left (hn p.1 ⟨h4.1, by linarith [h4.2]⟩) hC)
      have h6 : C * (δ / (C + 1) / (M + 1)) ≤ δ / (M + 1) := by
        rw [mul_div_assoc', mul_div_assoc']
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h7 : ‖imQ ((gaugeField he u (g n) (z n p.1)).1 p.2 - (w p.1).1 p.2)‖ ≤
          2 * (δ / (M + 1)) :=
        norm_imQ_le_of_abs_le fun k => (norm_le_pi_norm _ k).trans (h5.trans h6)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [WithLp.norm_toLp_fst, norm_smul, Real.norm_of_nonneg one_half_pos.le]
      linarith
    · rw [integral_mul_const, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  · ext k
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]

end SeibergWitten.VortexSurface

/-
The norms with exponent four on intervals of unit length: products and limits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Norms on intervals of unit length

The norm with exponent four on intervals of unit length bounds products with functions on the
product `ℝ × Y`.

## Main results

* `SeibergWitten.VortexSurface.IsCompactPath.windowFour_le_pathFour`: one interval.
* `SeibergWitten.VortexSurface.IsCompactPath.pathMean_le_of_windowFour_le`: products.
* `SeibergWitten.VortexSurface.windowFour_le_of_tendsto`: limits.
-/

open Manifold MeasureTheory
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {f : ℝ → Y → E}

include he

/-- Continuous functions on an interval. -/
private theorem memLp_window (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (s : ℝ) (q : ℝ≥0∞) :
    MemLp (fun p : ℝ × Y => f p.1 p.2) q
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : IsFiniteMeasure
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc s (s + 1) ×ˢ (Set.univ : Set Y)) hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_Icc.prod .univ)).2 (.of_forall hC))

/-- The norm on an interval. -/
private theorem ofReal_windowFour (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (s : ℝ) :
    ENNReal.ofReal (windowFour e f s) = eLpNorm (fun p : ℝ × Y => f p.1 p.2) 4
      ((volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ)) := by
  have h1 := memLp_window he hf s 4
  rw [← ofReal_lpNorm h1, lpNorm_eq_integral_norm_rpow_toReal four_ne_zero
    ENNReal.ofNat_ne_top h1.1, windowFour, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (integral_nonneg fun p => by positivity)]
  norm_num

/-- Bounds on an interval persist for limits. -/
theorem windowFour_le_of_tendsto {f : ℕ → ℝ → Y → E} {g : ℝ → Y → E}
    (hf : ∀ k, Continuous fun p : ℝ × Y => f k p.1 p.2) (hg : Continuous fun p : ℝ × Y => g p.1 p.2)
    (h : ∀ᵐ p : ℝ × Y ∂(volume.prod (frameVolume e)),
      Filter.Tendsto (fun k => f k p.1 p.2) .atTop (nhds (g p.1 p.2))) {s B : ℝ}
    (hB : ∀ k, windowFour e (f k) s ≤ B) : windowFour e g s ≤ B := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  refine (ENNReal.ofReal_le_ofReal_iff hB0).1 ((ofReal_windowFour he hg s).trans_le
    ((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hf k).aestronglyMeasurable) _
      (ae_restrict_of_ae h)).trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)))
  obtain ⟨k, hk⟩ := hb.exists
  exact hk.trans ((ofReal_windowFour he (hf k) s).symm.trans_le (ENNReal.ofReal_le_ofReal (hB k)))

omit he [CompactSpace Y] in
/-- The mean over all intervals of unit length. -/
private theorem lintegral_window [SFinite (frameVolume e)] {F : ℝ × Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s : ℝ, ∫⁻ p in Set.Icc s (s + 1) ×ˢ Set.univ, F p ∂(volume.prod (frameVolume e)) =
      ∫⁻ p, F p ∂(volume.prod (frameVolume e)) := by
  set K : ℝ → ℝ≥0∞ := (Set.Icc (-1) 0).indicator 1
  have hK : Measurable K := measurable_one.indicator measurableSet_Icc
  have h1 (s : ℝ) (p : ℝ × Y) :
      (Set.Icc s (s + 1) ×ˢ Set.univ).indicator F p = F p * K (s - p.1) := by
    have h2 : s - p.1 ∈ Set.Icc (-1 : ℝ) 0 ↔ p ∈ Set.Icc s (s + 1) ×ˢ Set.univ :=
      ⟨fun h => ⟨⟨by linarith [h.2], by linarith [h.1]⟩, trivial⟩,
        fun h => ⟨by linarith [h.1.2], by linarith [h.1.1]⟩⟩
    simp only [K, Set.indicator_apply, h2, Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp only [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), h1]
  rw [lintegral_lintegral_swap ((hF.comp measurable_snd).mul
    (hK.comp (measurable_fst.sub measurable_snd.fst))).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [lintegral_const_mul _ (f := fun s => K (s - p.1)) (hK.comp (measurable_id.sub_const _)),
    lintegral_sub_right_eq_self K, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  simp

namespace IsCompactPath

/-- The norm on an interval is bounded by that on the product. -/
theorem windowFour_le_pathFour (hf : IsCompactPath f) (s : ℝ) :
    windowFour e f s ≤ pathFour e f := by
  have := isFiniteMeasure_frameVolume he
  have h1 (a b : ℝ) : IntegrableOn (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 4) (Set.Icc a b ×ˢ Set.univ)
      (volume.prod (frameVolume e)) :=
    ((hf.1.norm.pow 4).integrable_of_hasCompactSupport
      (hf.2.mono fun p hp h0 => hp (by simp [show f p.1 p.2 = 0 from h0]))).integrableOn
  have h2 (t : ℝ) (ht : t ∈ Set.Icc s (s + 1)) :
      windowFour e f s ^ 2 ≤ windowFour e f (t - 1) ^ 2 + windowFour e f t ^ 2 := by
    have h3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
    simp only [windowFour, Real.sq_sqrt (Real.sqrt_nonneg _), sub_add_cancel]
    refine (Real.sqrt_le_sqrt ?_).trans
      (h3 (integral_nonneg fun p => by positivity) (integral_nonneg fun p => by positivity))
    rw [← integral_add_measure (h1 _ _) (h1 _ _)]
    refine integral_mono_measure ((Measure.restrict_mono (fun p hp => ?_) le_rfl).trans
      (Measure.restrict_union_le _ _)) (.of_forall fun p => by positivity)
      (Integrable.add_measure (h1 _ _) (h1 _ _))
    rcases le_total p.1 t with h3 | h3
    · exact .inl ⟨⟨by linarith [hp.1.1, ht.2], h3⟩, trivial⟩
    · exact .inr ⟨⟨h3, by linarith [hp.1.2, ht.1]⟩, trivial⟩
  obtain ⟨hc, hs⟩ := hf.continuous_windowFour he
  have h3 : Integrable fun s => windowFour e f s ^ 2 :=
    (hc.memLp_of_hasCompactSupport hs).integrable_sq
  refine Real.le_sqrt_of_sq_le ?_
  calc windowFour e f s ^ 2 = ∫ _ in s..s + 1, windowFour e f s ^ 2 := by simp
    _ ≤ ∫ t in s..s + 1, (windowFour e f (t - 1) ^ 2 + windowFour e f t ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) (by simp)
        ((h3.comp_sub_right 1).add h3).intervalIntegrable h2
    _ = ∫ t in s - 1..s + 1, windowFour e f t ^ 2 := by
      rw [intervalIntegral.integral_add (h3.comp_sub_right 1).intervalIntegrable
        h3.intervalIntegrable, intervalIntegral.integral_comp_sub_right
          (fun t => windowFour e f t ^ 2), add_sub_cancel_right,
        intervalIntegral.integral_add_adjacent_intervals h3.intervalIntegrable
          h3.intervalIntegrable]
    _ ≤ ∫ t, windowFour e f t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral h3 (.of_forall fun t => sq_nonneg _)

/-- **Products** of two functions. -/
theorem pathMean_le_of_windowFour_le {g : ℝ → Y → F} {h : ℝ → Y → G} (hg : IsCompactPath g)
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {B C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ s, windowFour e f s ≤ B) (hh : ∀ t y, ‖h t y‖ ≤ C * (‖f t y‖ * ‖g t y‖)) :
    pathMean e h ≤ C * B * pathFour e g := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  have hP : IsCompactPath fun t y => ‖f t y‖ * ‖g t y‖ :=
    hg.of_eq_zero (hf.norm.mul hg.1.norm) fun t y h0 => by simp [h0]
  obtain ⟨hc, hs⟩ := hg.continuous_windowFour he
  have hw : MemLp (windowFour e g) 2 := hc.memLp_of_hasCompactSupport hs
  refine (hP.pathMean_le_mul he hC fun t y => (hh t y).trans_eq ?_).trans ?_
  · rw [norm_mul, norm_norm, norm_norm]
  rw [mul_assoc, pathMean, pathFour, ← Real.sqrt_sq hB0, ← Real.sqrt_mul (sq_nonneg B)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
  simp only [norm_mul, norm_norm]
  -- the inequality of Cauchy and Schwarz on the intervals
  have h1 (s : ℝ) : ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, (‖f p.1 p.2‖ * ‖g p.1 p.2‖) ^ 2
      ∂(volume.prod (frameVolume e)) ≤ B ^ 2 * windowFour e g s ^ 2 := by
    have h2 := memLp_window he (f := fun t y => ‖f t y‖ ^ 2) (hf.norm.pow 2) s (ENNReal.ofReal 2)
    have h3 := memLp_window he (f := fun t y => ‖g t y‖ ^ 2) (hg.1.norm.pow 2) s (ENNReal.ofReal 2)
    have h4 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun p => sq_nonneg _) (.of_forall fun p => sq_nonneg _) h2 h3
    simp only [← mul_pow, ← Real.sqrt_eq_rpow, Real.rpow_two, ← pow_mul] at h4
    have h5 : windowFour e f s ^ 2 = _ := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h6 : windowFour e g s ^ 2 = _ := Real.sq_sqrt (Real.sqrt_nonneg _)
    exact h4.trans ((congrArg₂ (· * ·) h5.symm h6.symm).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB s) 2) (sq_nonneg _)))
  have h2 : Integrable (fun s => B ^ 2 * windowFour e g s ^ 2) := hw.integrable_sq.const_mul _
  have h3 : Continuous fun p : ℝ × Y => (‖f p.1 p.2‖ * ‖g p.1 p.2‖) ^ 2 := hP.1.pow 2
  have h4 : Integrable (fun p : ℝ × Y => (‖f p.1 p.2‖ * ‖g p.1 p.2‖) ^ 2)
      (volume.prod (frameVolume e)) := by
    refine h3.integrable_of_hasCompactSupport (hP.2.mono fun p hp h0 => hp ?_)
    exact (congrArg (· ^ 2) h0).trans (zero_pow two_ne_zero)
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun s => by positivity),
    ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun p => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun s => by positivity),
    ← lintegral_window h3.measurable.ennreal_ofReal]
  refine lintegral_mono fun s => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h4.integrableOn (.of_forall fun p => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h1 s)

end IsCompactPath

end SeibergWitten.VortexSurface

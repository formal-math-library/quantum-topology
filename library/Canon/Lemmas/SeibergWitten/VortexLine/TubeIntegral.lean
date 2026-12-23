/-
Integrals over tubes with a cut-off function.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Integrals with the cut-off function of a tube

## Main results

* `SeibergWitten.VortexLine.abs_integral_mul_sub_le`: integrals over discs.
* `SeibergWitten.VortexLine.LinearTube.abs_integral_cutoff_sub_le`: integrals over tubes with nearly
  constant integrals over the discs.
-/

open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

/-- The integral over a disc of a function near `m` with a cut-off. -/
theorem abs_integral_mul_sub_le {χ f m : ℂ → ℝ} {η δ C M : ℝ} (hη : 0 ≤ η)
    (hχ : ContinuousOn χ (ball 0 (3 * η))) (hf : ContinuousOn f (ball 0 (3 * η)))
    (hfb : ∃ B, ∀ z ∈ ball (0 : ℂ) (3 * η), ‖χ z * f z‖ ≤ B)
    (hm : ContinuousOn m (closedBall 0 η))
    (h1 : ∀ z, ‖z‖ < η → χ z = 1 ∧ |f z - m z| ≤ δ * m z + C)
    (h2 : ∀ z, η ≤ ‖z‖ → ‖z‖ < 3 * η → |χ z * f z| ≤ M) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    |(∫ z in ball 0 (3 * η), χ z * f z) - ∫ z in ball 0 η, m z| ≤
      δ * (∫ z in ball 0 η, m z) + (C + M) * (Real.pi * (3 * η) ^ 2) := by
  have hsub : ball (0 : ℂ) η ⊆ ball 0 (3 * η) := ball_subset_ball
      (le_mul_of_one_le_left hη (by norm_num))
  have hmi : IntegrableOn m (ball 0 η) :=
    (hm.integrableOn_compact (isCompact_closedBall 0 η)).mono_set ball_subset_closedBall
  have hgi : IntegrableOn ((ball (0 : ℂ) η).indicator m) (ball 0 (3 * η)) :=
    (hmi.integrable_indicator measurableSet_ball).integrableOn
  have hg : ∫ z in ball 0 (3 * η), (ball (0 : ℂ) η).indicator m z = ∫ z in ball 0 η, m z := by
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.2 hsub]
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) (3 * η))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨B, hB⟩ := hfb
  have hχf : IntegrableOn (fun z => χ z * f z) (ball 0 (3 * η)) :=
    .of_bound measure_ball_lt_top ((hχ.mul hf).aestronglyMeasurable measurableSet_ball) B
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall hB))
  have hvol : (volume.restrict (ball (0 : ℂ) (3 * η))).real Set.univ = Real.pi * (3 * η) ^ 2 := by
    rw [measureReal_restrict_apply_univ, measureReal_def, Complex.volume_ball]
    simp [hη, mul_comm]
  rw [← hg, ← integral_sub hχf hgi, ← integral_const_mul]
  have hc : ∫ _ in ball (0 : ℂ) (3 * η), (C + M) = (C + M) * (Real.pi * (3 * η) ^ 2) := by
    rw [integral_const, hvol, smul_eq_mul, mul_comm]
  rw [← hc, ← integral_add (hgi.const_mul δ) (integrable_const _),
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hgi.const_mul δ).add (integrable_const _))
    ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => ?_))
  rw [mem_ball_zero_iff] at hz
  obtain h | h := lt_or_ge ‖z‖ η
  · obtain ⟨h3, h4⟩ := h1 z h
    rw [Set.indicator_of_mem (mem_ball_zero_iff.2 h), h3, one_mul]
    exact h4.trans (add_le_add le_rfl (le_add_of_nonneg_right hM))
  · rw [Set.indicator_of_notMem fun h5 => h.not_gt (mem_ball_zero_iff.1 h5), sub_zero, mul_zero,
      zero_add]
    exact (h2 z h hz).trans (le_add_of_nonneg_left hC)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  [T2Space Y]

include he in
/-- The cut-off function of a tube is smooth on the manifold. -/
theorem LinearTube.contMDiff_extend_cutoff (T : LinearTube e) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T.extend fun p => T.cutoff p.2) :=
  T.contMDiff_extend he (T.contDiff_cutoff.comp contDiff_snd) (fun _ _ => rfl)
    (show 2 * T.radius / 3 < T.radius by linarith [T.radius_pos]) fun _ hp => T.cutoff_eq_zero hp

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- Integrals over a tube with nearly constant integrals over the discs. -/
theorem LinearTube.abs_integral_cutoff_sub_le (T : LinearTube e) {f : Y → ℝ} (hf : Continuous f)
    {c ε : ℝ} (h : ∀ t, |(∫ z in ball 0 T.radius, T.cutoff z * f (T (t, z))) - c| ≤ ε) :
    |(∫ y, T.extend (fun p => T.cutoff p.2) y * f y ∂frameVolume e) - c * T.period| ≤
      ε * T.period := by
  have hR := T.radius_pos
  set χ := T.extend fun p => T.cutoff p.2 with hχ
  have hχc : Continuous χ := (T.contMDiff_extend_cutoff (he := he)).continuous
  have hχT {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) : χ (T p) = T.cutoff p.2 :=
    T.extend_apply (fun _ _ => rfl) hp
  set A := ∫ z in ball (0 : ℂ) T.radius, T.cutoff z with hA
  have hci : IntegrableOn T.cutoff (ball 0 T.radius) :=
    (T.contDiff_cutoff.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 T.radius)).mono_set ball_subset_closedBall
  have hA0 : 0 < A := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => (T.cutoff_mem_Icc z).1)
      hci).2 ?_
    refine lt_of_lt_of_le (measure_ball_pos volume (0 : ℂ) (r := T.radius / 3) (by positivity))
      (measure_mono fun z hz => ⟨?_, ball_subset_ball (div_le_self hR.le (by norm_num)) hz⟩)
    rw [Function.mem_support, T.cutoff_eq_one (mem_ball_zero_iff.1 hz).le]
    exact one_ne_zero
  have key {g : Y → ℝ} (hg : Continuous g) : ∫ y, χ y * g y ∂frameVolume e =
      ∫ t in 0..T.period, ∫ z in ball 0 T.radius, T.cutoff z * g (T (t, z)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T.image T.radius)
      (fun y hy => by rw [hχ, T.extend_eq_zero hy, zero_mul]),
      T.integral_image he (f := fun y => χ y * g y) (hχc.mul hg) le_rfl]
    refine intervalIntegral.integral_congr fun t _ => setIntegral_congr_fun measurableSet_ball
      fun z hz => ?_
    simp only [hχT (p := (t, z)) (mem_ball_zero_iff.1 hz)]
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hfi (t : ℝ) : IntegrableOn (fun z => T.cutoff z * f (T (t, z))) (ball 0 T.radius) := by
    refine Integrable.bdd_mul (c := 1) (g := fun z => f (T (t, z))) ?_
      T.contDiff_cutoff.continuous.aestronglyMeasurable (.of_forall fun z => ?_)
    · have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) T.radius)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine .of_bound (ContinuousOn.aestronglyMeasurable (fun z hz => ?_) measurableSet_ball) B
        (.of_forall fun z => hB _ (Set.mem_univ _))
      exact (hf.continuousAt.comp ((T.contMDiffAt (mem_ball_zero_iff.1 hz)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
    · rw [Real.norm_of_nonneg (T.cutoff_mem_Icc z).1]
      exact (T.cutoff_mem_Icc z).2
  have h1 : (∫ y, χ y * f y ∂frameVolume e) - c * T.period =
      ∫ t in 0..T.period, ((∫ z in ball 0 T.radius, T.cutoff z * f (T (t, z))) - c) := by
    have h2 := key (g := fun y => f y - c / A) (hf.sub continuous_const)
    have h3 := key (g := fun _ => 1) continuous_const
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
    have h4 (t : ℝ) : ∫ z in ball 0 T.radius, T.cutoff z * (f (T (t, z)) - c / A) =
        (∫ z in ball 0 T.radius, T.cutoff z * f (T (t, z))) - c := by
      simp only [mul_sub]
      rw [integral_sub (hfi t) (hci.mul_const _), integral_mul_const, ← hA,
        mul_div_cancel₀ _ hA0.ne']
    simp only [h4] at h2
    rw [← h2]
    have h5 : Integrable (fun y => χ y * f y) (frameVolume e) := hi (hχc.mul hf)
    have h6 : Integrable (fun y => χ y * (c / A)) (frameVolume e) := hi (hχc.mul continuous_const)
    simp only [mul_sub]
    rw [integral_sub h5 h6, integral_mul_const, h3, ← hA]
    field_simp
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) (f := fun t =>
    (∫ z in ball 0 T.radius, T.cutoff z * f (T (t, z))) - c) fun t _ => h t).trans_eq ?_
  rw [sub_zero, abs_of_pos T.period_pos]

end SeibergWitten.VortexLine

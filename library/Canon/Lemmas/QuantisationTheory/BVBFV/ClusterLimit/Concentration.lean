/-
A shrinking cluster carries no mass when its flat model integrates to zero.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# No mass at a shrinking cluster

Let `f h (w, y)` be integrands with relative coordinates `y` of the clusters and other coordinates
`w`.  At radius `r` suppose that `r ^ d f h (w, r y)` differs from the flat model of width `h / r`
by `κ r`, which tends to zero, times a weight whose integral over the unit ball is bounded
uniformly in the width, that the flat model of width one scales to below that weight, and that
its integral in `y` vanishes.  Then the mass of `f h` within distance `r` of the diagonal is as
small as wished for small `r` and `h`.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integrable_of_scaled_bound`: the flat model is integrable.
* `QuantisationTheory.BVBFV.ClusterLimit.eventually_abs_integral_cutOff_le`: the concentration
  lemma.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {W Y : Type*} [MeasurableSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure W} {ν : Measure Y}

/-- Configurations with relative coordinates in the unit ball. -/
def unitTube : Set (W × Y) :=
  univ ×ˢ closedBall 0 1

omit [NormedSpace ℝ Y] in
theorem measurableSet_unitTube : MeasurableSet (unitTube (W := W) (Y := Y)) :=
  MeasurableSet.univ.prod isClosed_closedBall.measurableSet

/-- Scaling of the relative coordinates. -/
def scaleRelative {r : ℝ} (hr : r ≠ 0) : W × Y ≃ᵐ W × Y :=
  (MeasurableEquiv.refl W).prodCongr (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv

theorem scaleRelative_apply {r : ℝ} (hr : r ≠ 0) (z : W × Y) :
    scaleRelative hr z = (z.1, r • z.2) :=
  rfl

variable [SFinite μ] [FiniteDimensional ℝ Y] [ν.IsAddHaarMeasure]

/-- The measure of scaled relative coordinates. -/
theorem map_scaleRelative {r : ℝ} (hr : r ≠ 0) :
    (μ.prod ν).map (scaleRelative hr) =
      ENNReal.ofReal |(r ^ finrank ℝ Y)⁻¹| • μ.prod ν := by
  show (μ.prod ν).map (Prod.map id (r • ·)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul r), Measure.map_id,
    Measure.map_addHaar_smul _ hr, Measure.prod_smul_right]

/-- The change of variables in the relative coordinates. -/
theorem integral_scaleRelative {r : ℝ} (hr : r ≠ 0) (F : W × Y → ℝ) :
    ∫ z, F z ∂μ.prod ν =
      |r ^ finrank ℝ Y| * ∫ z, F (z.1, r • z.2) ∂μ.prod ν := by
  have h := integral_map_equiv (scaleRelative hr) F (μ := μ.prod ν)
  rw [map_scaleRelative, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    at h
  simp only [scaleRelative_apply] at h
  rw [← h, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ (pow_ne_zero _ hr), abs_one, one_mul]

/-- Integrability in scaled relative coordinates. -/
theorem integrable_scaleRelative {r : ℝ} (hr : r ≠ 0) {F : W × Y → ℝ} :
    Integrable (fun z => F (z.1, r • z.2)) (μ.prod ν) ↔ Integrable F (μ.prod ν) := by
  have h := (scaleRelative hr).measurableEmbedding.integrable_map_iff (μ := μ.prod ν) (g := F)
  rw [map_scaleRelative, integrable_smul_measure (by simpa using abs_pos.2 (inv_ne_zero
    (pow_ne_zero _ hr))) ENNReal.ofReal_ne_top] at h
  exact h.symm

variable {g : ℝ → W × Y → ℝ} {Φ : W × Y → ℝ} {C : ℝ}
  (hg : ∀ h ∈ Ioc (0 : ℝ) 1, IntegrableOn (g h) unitTube (μ.prod ν) ∧
    ∫ z in unitTube, g h z ∂μ.prod ν ≤ C)
  (hΦm : AEStronglyMeasurable Φ (μ.prod ν))
  (hflat : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂μ.prod ν, z ∈ unitTube →
    |(h ^ finrank ℝ Y)⁻¹ * Φ (z.1, h⁻¹ • z.2)| ≤ g h z)

include hg hΦm hflat in
/-- **The flat model of width one is integrable**, its integrals over larger and larger balls
being those of the scaled models over the unit ball. -/
theorem integrable_of_scaled_bound : Integrable Φ (μ.prod ν) := by
  let B : ℕ → Set (W × Y) := fun k => univ ×ˢ closedBall 0 ((k : ℝ) + 1)
  have hB : AECover (μ.prod ν) atTop B := by
    refine ⟨Eventually.of_forall fun z => ?_,
      fun k => MeasurableSet.univ.prod isClosed_closedBall.measurableSet⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z.2‖)] with k hk
    exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (hk.trans (le_add_of_nonneg_right zero_le_one))⟩
  have key : ∀ k, IntegrableOn Φ (B k) (μ.prod ν) ∧ ∫ z in B k, ‖Φ z‖ ∂μ.prod ν ≤ C := fun k => by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hh : R⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hR, inv_le_one_of_one_le₀ (by simp [R])⟩
    obtain ⟨hgi, hgC⟩ := hg _ hh
    have hiff : ∀ z : W × Y, (z.1, R • z.2) ∈ B k ↔ z ∈ unitTube := fun z => by
      simp only [B, unitTube, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR]
      exact mul_le_iff_le_one_right hR
    have hm : AEStronglyMeasurable (fun z : W × Y => R ^ finrank ℝ Y * Φ (z.1, R • z.2))
        (μ.prod ν) := by
      refine (hΦm.comp_quasiMeasurePreserving ?_).const_mul _
      refine ⟨(scaleRelative hR.ne').measurable, ?_⟩
      show (μ.prod ν).map (scaleRelative hR.ne') ≪ μ.prod ν
      rw [map_scaleRelative]
      exact Measure.smul_absolutelyContinuous
    have hle : ∀ᵐ z ∂(μ.prod ν).restrict unitTube,
        ‖R ^ finrank ℝ Y * Φ (z.1, R • z.2)‖ ≤ g R⁻¹ z := by
      rw [ae_restrict_iff' measurableSet_unitTube]
      filter_upwards [hflat _ hh] with z hz hmem
      simpa [inv_pow, Real.norm_eq_abs] using hz hmem
    have hi : IntegrableOn (fun z : W × Y => R ^ finrank ℝ Y * Φ (z.1, R • z.2)) unitTube
        (μ.prod ν) := Integrable.mono' hgi hm.restrict hle
    have hind : ∀ z : W × Y, (B k).indicator Φ (z.1, R • z.2) =
        unitTube.indicator (fun z => Φ (z.1, R • z.2)) z := fun z => by
      by_cases hz : z ∈ unitTube
      · rw [indicator_of_mem hz, indicator_of_mem ((hiff z).2 hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hiff z).1 h)]
    have hpow : (0 : ℝ) < R ^ finrank ℝ Y := pow_pos hR _
    have hint : IntegrableOn Φ (B k) (μ.prod ν) := by
      rw [← integrable_indicator_iff (hB.measurableSet k), ← integrable_scaleRelative hR.ne']
      simp only [hind]
      rw [integrable_indicator_iff measurableSet_unitTube]
      exact (hi.const_mul (R ^ finrank ℝ Y)⁻¹).congr (Eventually.of_forall fun z => by field_simp)
    refine ⟨hint, le_trans (le_of_eq ?_) ((integral_mono_ae hi.norm hgi hle).trans hgC)⟩
    rw [← integral_indicator (hB.measurableSet k), integral_scaleRelative hR.ne',
      ← integral_indicator measurableSet_unitTube, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ unitTube
    · rw [indicator_of_mem hz, indicator_of_mem ((hiff z).2 hz), norm_mul,
        Real.norm_of_nonneg hpow.le, abs_of_pos hpow]
    · simp [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hiff z).1 h)]
  exact hB.integrable_of_integral_norm_bounded C (fun k => (key k).1)
    (Eventually.of_forall fun k => (key k).2)

include hg hΦm hflat in
/-- **No mass at a shrinking cluster.** -/
theorem eventually_abs_integral_cutOff_le
    (hzero : ∀ᵐ w ∂μ, ∫ y, Φ (w, y) ∂ν = 0) {f : ℝ → W × Y → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfm : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (f h) (μ.prod ν))
    {κ : ℝ → ℝ} (hκ : Tendsto κ (𝓝[>] 0) (𝓝 0))
    (hscaled : ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ h ∈ Ioc (0 : ℝ) r, ∀ᵐ z ∂μ.prod ν, z ∈ unitTube →
      |r ^ finrank ℝ Y * f h (z.1, r • z.2) -
          ((h / r) ^ finrank ℝ Y)⁻¹ * Φ (z.1, (h / r)⁻¹ • z.2)| ≤ κ r * g (h / r) z)
    {χ : W × Y → ℝ} (hχm : Measurable χ) {M : ℝ} (hχ : ∀ z, |χ z| ≤ M)
    (hχc : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w y, ‖y‖ ≤ δ → |χ (w, y) - χ (w, 0)| ≤ ε)
    {θ : Y → ℝ} (hθc : Continuous θ) (hθ : ∀ y, |θ y| ≤ 1)
    (hθsupp : ∀ y, 1 < ‖y‖ → θ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |∫ z, χ z * θ (r⁻¹ • z.2) * f h z ∂μ.prod ν| ≤ ε := by
  set d := finrank ℝ Y
  have hΦ := integrable_of_scaled_bound hg hΦm hflat
  -- the integral of the scaled flat model against the value at the diagonal tends to zero
  have hM : ∀ w : W, |χ (w, 0)| ≤ M := fun w => hχ _
  have hI : Tendsto (fun h : ℝ => ∫ z, χ (z.1, 0) * θ (h • z.2) * Φ z ∂μ.prod ν) (𝓝[>] 0)
      (𝓝 0) := by
    have hlim : ∫ z, χ (z.1, 0) * θ 0 * Φ z ∂μ.prod ν = 0 := by
      have hi : Integrable (fun z => χ (z.1, 0) * θ 0 * Φ z) (μ.prod ν) :=
        hΦ.bdd_mul (c := M * 1)
          ((hχm.comp (measurable_fst.prodMk measurable_const)).mul_const
            _).aestronglyMeasurable (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM _) (hθ 0) (abs_nonneg _) ((abs_nonneg _).trans (hM z.1)))
      rw [integral_prod _ hi]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero] with w hw
      simp [integral_const_mul, hw]
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ z, χ (z.1, 0) * θ 0 * Φ z ∂μ.prod ν) from congrArg 𝓝 hlim.symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => M * |Φ z|)
      (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_) (hΦ.abs.const_mul M)
      (Eventually.of_forall fun z => ?_)
    · exact ((hχm.comp (measurable_fst.prodMk measurable_const)).mul
        (hθc.measurable.comp (measurable_snd.const_smul h))).aestronglyMeasurable.mul hΦm
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (hθ _)).trans
        (hM _)) (abs_nonneg _)
    · have h0 : Tendsto (fun h : ℝ => θ (h • z.2)) (𝓝[>] 0) (𝓝 (θ ((0 : ℝ) • z.2))) :=
        ((hθc.comp (continuous_id.smul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_smul] at h0
      exact (h0.const_mul _).mul_const _
  have hM1 : 0 < |M| + 1 := by positivity
  have hC1 : 0 < |C| + 1 := by positivity
  set η := ε / (3 * ((|M| + 1) * (|C| + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδχ⟩ := hχc η hη0
  filter_upwards [Ioc_mem_nhdsGT (lt_min hr₀ (lt_min hδ one_pos)),
    hκ.eventually (ge_mem_nhds hη0)] with r hr hrη
  obtain ⟨hr0, hrle⟩ := hr
  simp only [le_min_iff] at hrle
  obtain ⟨hrr₀, hrδ, hr1⟩ := hrle
  have hdiv : Tendsto (fun h : ℝ => h / r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const r).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact div_pos hh hr0
  have hev := (hI.comp hdiv).eventually (Metric.ball_mem_nhds (0 : ℝ)
    (show 0 < ε / 3 by positivity))
  filter_upwards [Ioc_mem_nhdsGT hr0, hev, hfm] with h hh hIh hfmh
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hIh
  have hh' : h / r ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hh.1 hr0, (div_le_one hr0).2 hh.2⟩
  obtain ⟨hgi, hgC⟩ := hg _ hh'
  set h' := h / r
  have hpow : (0 : ℝ) < r ^ d := pow_pos hr0 _
  have hpow' : (0 : ℝ) < h' ^ d := pow_pos hh'.1 _
  let F : W × Y → ℝ := fun z => r ^ d * f h (z.1, r • z.2)
  let Φ' : W × Y → ℝ := fun z => (h' ^ d)⁻¹ * Φ (z.1, h'⁻¹ • z.2)
  -- in scaled coordinates
  have hchange : ∫ z, χ z * θ (r⁻¹ • z.2) * f h z ∂μ.prod ν =
      ∫ z, χ (z.1, r • z.2) * θ z.2 * F z ∂μ.prod ν := by
    rw [integral_scaleRelative hr0.ne', ← integral_const_mul, abs_of_pos hpow]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [F, inv_smul_smul₀ hr0.ne']
    ring
  have hΦ' : Integrable Φ' (μ.prod ν) :=
    ((integrable_scaleRelative (inv_ne_zero hh'.1.ne')).2 hΦ).const_mul _
  have hJ : Integrable (fun z => χ (z.1, 0) * θ z.2 * Φ' z) (μ.prod ν) := by
    refine hΦ'.bdd_mul (c := M * 1) ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hχm.comp (measurable_fst.prodMk measurable_const)).mul
        (hθc.measurable.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _) (hθ _) (abs_nonneg _) ((abs_nonneg _).trans (hM z.1))
  have hJI : ∫ z, χ (z.1, 0) * θ z.2 * Φ' z ∂μ.prod ν =
      ∫ z, χ (z.1, 0) * θ (h' • z.2) * Φ z ∂μ.prod ν := by
    rw [integral_scaleRelative hh'.1.ne', ← integral_const_mul, abs_of_pos hpow']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Φ', inv_smul_smul₀ hh'.1.ne']
    field_simp
  -- the difference is small
  have hdiff : ∀ᵐ z ∂μ.prod ν, ‖χ (z.1, r • z.2) * θ z.2 * F z - χ (z.1, 0) * θ z.2 * Φ' z‖ ≤
      unitTube.indicator (fun z => (|M| + 1) * (2 * η) * g h' z) z := by
    filter_upwards [hscaled r ⟨hr0, hrr₀⟩ h hh, hflat h' hh'] with z hz1 hz2
    by_cases hz : z ∈ unitTube
    swap
    · have h1 : 1 < ‖z.2‖ := by
        simpa [unitTube] using hz
      simp [hθsupp _ h1, indicator_of_notMem hz]
    rw [indicator_of_mem hz, Real.norm_eq_abs]
    have hy : ‖r • z.2‖ ≤ δ := by
      have hz2' : ‖z.2‖ ≤ 1 := by simpa [unitTube] using hz
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le hz2').trans hrδ
    have hg0 : 0 ≤ g h' z := (abs_nonneg _).trans (hz2 hz)
    calc |χ (z.1, r • z.2) * θ z.2 * F z - χ (z.1, 0) * θ z.2 * Φ' z|
        = |θ z.2| * |χ (z.1, r • z.2) * (F z - Φ' z) +
            (χ (z.1, r • z.2) - χ (z.1, 0)) * Φ' z| := by
          rw [← abs_mul]; ring_nf
      _ ≤ 1 * (|M| * (η * g h' z) + η * g h' z) := by
          refine mul_le_mul (hθ _) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
            zero_le_one
          · rw [abs_mul]
            exact mul_le_mul ((hχ _).trans (le_abs_self M))
              ((hz1 hz).trans (mul_le_mul_of_nonneg_right hrη hg0)) (abs_nonneg _) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul (hδχ _ _ hy) (hz2 hz) (abs_nonneg _) hη0.le
      _ ≤ (|M| + 1) * (2 * η) * g h' z := by
          have : 0 ≤ (|M| + 1) * (η * g h' z) := by positivity
          nlinarith
  have hdint : Integrable
      (fun z => χ (z.1, r • z.2) * θ z.2 * F z - χ (z.1, 0) * θ z.2 * Φ' z) (μ.prod ν) := by
    refine Integrable.mono' ((integrable_indicator_iff measurableSet_unitTube).2
      (hgi.const_mul _)) (AEStronglyMeasurable.sub ?_ hJ.aestronglyMeasurable) hdiff
    refine (((hχm.comp (measurable_fst.prodMk (measurable_snd.const_smul r))).mul
      (hθc.measurable.comp measurable_snd)).aestronglyMeasurable).mul
        (((hfmh.comp_quasiMeasurePreserving ⟨(scaleRelative hr0.ne').measurable, ?_⟩)).const_mul _)
    show (μ.prod ν).map (scaleRelative hr0.ne') ≪ μ.prod ν
    rw [map_scaleRelative]
    exact Measure.smul_absolutelyContinuous
  have hsmall : |∫ z, (χ (z.1, r • z.2) * θ z.2 * F z - χ (z.1, 0) * θ z.2 * Φ' z) ∂μ.prod ν| ≤
      (|M| + 1) * (2 * η) * |C| := by
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_unitTube).2
      (hgi.const_mul _)) hdiff).trans ?_
    rw [integral_indicator measurableSet_unitTube, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgC.trans (le_abs_self C)) (by positivity)
  have hsplit : ∫ z, χ (z.1, r • z.2) * θ z.2 * F z ∂μ.prod ν =
      (∫ z, (χ (z.1, r • z.2) * θ z.2 * F z - χ (z.1, 0) * θ z.2 * Φ' z) ∂μ.prod ν) +
        ∫ z, χ (z.1, 0) * θ z.2 * Φ' z ∂μ.prod ν := by
    rw [← integral_add hdint hJ]
    simp
  rw [hchange, hsplit, hJI]
  refine (abs_add_le _ _).trans ?_
  have hbound : (|M| + 1) * (2 * η) * |C| ≤ 2 * ε / 3 := by
    calc (|M| + 1) * (2 * η) * |C| ≤ (|M| + 1) * (2 * η) * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 2 * ε / 3 := by rw [hη]; field_simp
  linarith

end QuantisationTheory.BVBFV.ClusterLimit

end

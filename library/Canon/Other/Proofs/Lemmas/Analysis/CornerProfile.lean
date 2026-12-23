import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rounding the corners of a closing arc

The cap `t ↦ cos (2 π t)`, `|t| ≤ 1/4`, is squeezed by a change of the line that is the identity up
to zero and has a small slope after `σ`; meanwhile a parameter `θ` runs from `-1` to `1`, at a
speed that vanishes at the two ends. The path `t ↦ (squeeze σ (cos (2 π t)), turning σ t)` is the
segment `{0} × [-1, 1]` with two rounded corners.

If a function of two variables is monotone on the segment and not critical in the normal direction
at its ends, then for small `σ` it has only simple critical points on the path, and at most one
maximum, which needs the signs of a corner that is one.

## Main definitions

* `Canon.CornerProfile.squeeze`, `Canon.CornerProfile.turning`, `Canon.CornerProfile.path`.

## Main statements

* `Canon.CornerProfile.exists_small`: the count on the rounded path.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter MeasureTheory

namespace Canon.CornerProfile

/-- The slope of the squeeze: `1` up to zero and `σ` from `σ` on. -/
def slope (σ x : ℝ) : ℝ := 1 - (1 - σ) * smoothTransition (x / σ)

/-- The change of the line with the slope `slope σ` that fixes zero. -/
def squeeze (σ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, slope σ s

/-- The speed of the turning before normalisation. -/
def speed (σ t : ℝ) : ℝ := smoothTransition (cos (2 * π * t) / σ)

/-- The factor that makes the turning cover the segment from `-1` to `1`. -/
def rate (σ : ℝ) : ℝ := 2 / ∫ s in (-(1 / 4) : ℝ)..(1 / 4), speed σ s

/-- The parameter of the segment along the rounded path. -/
def turning (σ t : ℝ) : ℝ := -1 + rate σ * ∫ s in (-(1 / 4) : ℝ)..t, speed σ s

/-- The rounded path. -/
def path (σ t : ℝ) : ℝ × ℝ := (squeeze σ (cos (2 * π * t)), turning σ t)

variable {σ : ℝ}

lemma contDiff_slope (σ : ℝ) : ContDiff ℝ ∞ (slope σ) :=
  contDiff_const.sub (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.div_const σ)))

lemma contDiff_speed (σ : ℝ) : ContDiff ℝ ∞ (speed σ) :=
  smoothTransition.contDiff.comp
    ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const σ)

lemma hasDerivAt_squeeze (σ x : ℝ) : HasDerivAt (squeeze σ) (slope σ x) x :=
  ((contDiff_slope σ).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma hasDerivAt_turning (σ t : ℝ) : HasDerivAt (turning σ) (rate σ * speed σ t) t :=
  ((((contDiff_speed σ).continuous.integral_hasStrictDerivAt _ t).hasDerivAt).const_mul _).const_add
    _

lemma contDiff_squeeze (σ : ℝ) : ContDiff ℝ ∞ (squeeze σ) :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_squeeze σ x).differentiableAt,
    by rw [funext fun x => (hasDerivAt_squeeze σ x).deriv]; exact contDiff_slope σ⟩

lemma contDiff_turning (σ : ℝ) : ContDiff ℝ ∞ (turning σ) :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_turning σ t).differentiableAt,
    by rw [funext fun t => (hasDerivAt_turning σ t).deriv]
       exact contDiff_const.mul (contDiff_speed σ)⟩

lemma slope_le_one (hσ : σ ≤ 1) (x : ℝ) : slope σ x ≤ 1 := by
  have := mul_nonneg (sub_nonneg.2 hσ) (smoothTransition.nonneg (x / σ))
  simp only [slope]; linarith

lemma le_slope (hσ : σ ≤ 1) (x : ℝ) : σ ≤ slope σ x := by
  have := mul_le_mul_of_nonneg_left (smoothTransition.le_one (x / σ)) (sub_nonneg.2 hσ)
  simp only [slope]; linarith

lemma slope_of_nonpos (hσ : 0 ≤ σ) {x : ℝ} (hx : x ≤ 0) : slope σ x = 1 := by
  simp [slope, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hσ)]

lemma slope_of_le (hσ : 0 < σ) {x : ℝ} (hx : σ ≤ x) : slope σ x = σ := by
  simp [slope, smoothTransition.one_of_one_le ((one_le_div hσ).2 hx)]

lemma strictMono_squeeze (hσ : 0 < σ) (hσ' : σ ≤ 1) : StrictMono (squeeze σ) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_squeeze σ x).deriv]; exact hσ.trans_le (le_slope hσ' x)

lemma squeeze_of_nonpos (hσ : 0 ≤ σ) {x : ℝ} (hx : x ≤ 0) : squeeze σ x = x := by
  rw [squeeze, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs =>
    slope_of_nonpos hσ (by rw [uIcc_of_ge hx] at hs; exact hs.2)]
  simp

@[simp] lemma squeeze_zero (σ : ℝ) : squeeze σ 0 = 0 := by simp [squeeze]

lemma squeeze_nonneg (hσ : 0 < σ) (hσ' : σ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ squeeze σ x :=
  (squeeze_zero σ).ge.trans ((strictMono_squeeze hσ hσ').monotone hx)

lemma squeeze_le (hσ : 0 < σ) (hσ' : σ ≤ 1) {x : ℝ} (hx : x ≤ 1) : squeeze σ x ≤ 2 * σ := by
  refine ((strictMono_squeeze hσ hσ').monotone hx).trans ?_
  have hi := fun a b : ℝ => (contDiff_slope σ).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) a b
  rw [squeeze, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 σ) (hi σ 1)]
  have h1 : ∫ s in (0 : ℝ)..σ, slope σ s ≤ σ := by
    refine (intervalIntegral.integral_mono_on hσ.le (hi 0 σ) intervalIntegrable_const
      fun s _ => slope_le_one hσ' s).trans_eq ?_
    simp
  have h2 : ∫ s in σ..1, slope σ s ≤ σ := by
    refine (intervalIntegral.integral_mono_on hσ' (hi σ 1)
      (intervalIntegrable_const (c := σ)) fun s hs => (slope_of_le hσ hs.1).le).trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  linarith

lemma speed_nonneg (σ t : ℝ) : 0 ≤ speed σ t := smoothTransition.nonneg _

lemma cos_pos_of_abs_lt {t : ℝ} (h : |t| < 1 / 4) : 0 < cos (2 * π * t) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

lemma cos_nonpos_of_le_abs {t : ℝ} (h : 1 / 4 ≤ |t|) (h' : |t| ≤ 1 / 2) :
    cos (2 * π * t) ≤ 0 := by
  rw [show cos (2 * π * t) = cos (2 * π * |t|) by
    rcases abs_choice t with e | e <;> rw [e]; rw [mul_neg, cos_neg]]
  exact cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

lemma speed_eq_zero (hσ : 0 ≤ σ) {t : ℝ} (h : 1 / 4 ≤ |t|) (h' : |t| ≤ 1 / 2) : speed σ t = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_le_abs h h') hσ)

/-- The speed integrates to at least `1/4` and at most `1/2` over the cap. -/
lemma integral_speed_mem (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) :
    ∫ s in (-(1 / 4) : ℝ)..(1 / 4), speed σ s ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  have hi := fun a b : ℝ => (contDiff_speed σ).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) a b
  constructor
  · refine le_trans ?_ (intervalIntegral.integral_mono_interval (c := -(1 / 4)) (d := 1 / 4)
      (a := -(1 / 8)) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (Eventually.of_forall (speed_nonneg σ)) (hi _ _))
    refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on (f := fun _ => (1 : ℝ))
      (by norm_num) intervalIntegrable_const (hi _ _) fun s hs => ?_)
    · norm_num
    · refine ge_of_eq (smoothTransition.one_of_one_le ((one_le_div hσ).2 (hσ'.trans ?_)))
      rw [← cos_pi_div_three, show cos (2 * π * s) = cos (2 * π * |s|) by
        rcases abs_choice s with e | e <;> rw [e]; rw [mul_neg, cos_neg]]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        (by nlinarith [pi_pos, abs_le.2 hs])
  · refine (intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) (by norm_num) (hi _ _)
      intervalIntegrable_const fun s _ => smoothTransition.le_one _).trans ?_
    norm_num

lemma rate_mem (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) : rate σ ∈ Icc (4 : ℝ) 8 := by
  obtain ⟨h1, h2⟩ := integral_speed_mem hσ hσ'
  have h0 : 0 < ∫ s in (-(1 / 4) : ℝ)..(1 / 4), speed σ s := by linarith
  exact ⟨(le_div_iff₀ h0).2 (by linarith), (div_le_iff₀ h0).2 (by linarith)⟩

@[simp] lemma turning_left (σ : ℝ) : turning σ (-(1 / 4)) = -1 := by simp [turning]

lemma turning_right (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) : turning σ (1 / 4) = 1 := by
  have h0 : (∫ s in (-(1 / 4) : ℝ)..(1 / 4), speed σ s) ≠ 0 := by
    linarith [(integral_speed_mem hσ hσ').1]
  rw [turning, rate, div_mul_cancel₀ _ h0]; norm_num

lemma monotone_turning (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) : Monotone (turning σ) :=
  monotone_of_deriv_nonneg ((contDiff_turning σ).differentiable (by simp)) fun t => by
    rw [(hasDerivAt_turning σ t).deriv]
    exact mul_nonneg (by linarith [(rate_mem hσ hσ').1]) (speed_nonneg σ t)

lemma turning_mem (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    turning σ t ∈ Icc (-1 : ℝ) 1 := by
  have hm := monotone_turning hσ hσ'
  refine ⟨(turning_left σ).ge.trans (hm (by linarith [abs_le.1 ht])), ?_⟩
  exact (hm (by linarith [abs_le.1 ht] : t ≤ 1 / 4)).trans_eq (turning_right hσ hσ')

lemma strictMonoOn_turning (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) :
    StrictMonoOn (turning σ) (Icc (-(1 / 4)) (1 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_turning σ).continuous.continuousOn
    fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_turning σ t).deriv]
      exact mul_pos (by linarith [(rate_mem hσ hσ').1])
        (smoothTransition.pos_of_pos (div_pos (cos_pos_of_abs_lt (abs_lt.2 ht)) hσ))

/-- Between the cap and the half turn the turning stands still. -/
lemma turning_eq (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) {t : ℝ} (h : 1 / 4 ≤ |t|) (h' : |t| ≤ 1 / 2) :
    turning σ t = if 0 ≤ t then 1 else -1 := by
  have hi := fun a b : ℝ => (contDiff_speed σ).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) a b
  split_ifs with ht
  · rw [abs_of_nonneg ht] at h h'
    rw [← turning_right hσ hσ', turning, turning,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 4)) (1 / 4)) (hi (1 / 4) t),
      intervalIntegral.integral_congr (a := 1 / 4) (b := t) (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le h] at hs
      exact speed_eq_zero hσ.le (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
        (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
  · rw [abs_of_neg (not_le.1 ht)] at h h'
    rw [turning, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_ge (by linarith)] at hs
      exact speed_eq_zero hσ.le (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
        (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])

/-- Near the ends of the cap the turning is near the ends of the segment. -/
lemma abs_turning_sub_le (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (t u : ℝ) :
    |turning σ t - turning σ u| ≤ 8 * |t - u| := by
  obtain ⟨h1, h2⟩ := rate_mem hσ hσ'
  have hi := fun a b : ℝ => (contDiff_speed σ).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) a b
  have e : turning σ t - turning σ u = rate σ * ∫ s in u..t, speed σ s := by
    rw [turning, turning, ← intervalIntegral.integral_interval_sub_left (hi _ t) (hi _ u)]
    ring
  have hb : |∫ s in u..t, speed σ s| ≤ 1 * |t - u| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg σ s)]
      exact smoothTransition.le_one _
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ rate σ)]
  nlinarith [abs_nonneg (∫ s in u..t, speed σ s), abs_nonneg (t - u)]

/-- Where the cap is lower than `σ` the parameter is within `σ / 4` of an end. -/
lemma le_abs_of_cos_le {t : ℝ} (ht : |t| ≤ 1 / 4) (h : cos (2 * π * t) ≤ σ) :
    1 / 4 - σ / 4 ≤ |t| := by
  have hb := one_sub_mul_le_cos (x := 2 * π * |t|) (by positivity) (by nlinarith [pi_pos])
  rw [show cos (2 * π * |t|) = cos (2 * π * t) by
    rcases abs_choice t with e | e <;> rw [e]; rw [mul_neg, cos_neg]] at hb
  have e : 2 / π * (2 * π * |t|) = 4 * |t| := by field_simp; ring
  linarith

/-- All zeros on an interval of a function having negative derivative there, there is at most
one. -/
lemma eq_of_zeros_descending {g : ℝ → ℝ} {a b : ℝ} (hg : ∀ z ∈ Icc a b, DifferentiableAt ℝ g z)
    (h : ∀ z ∈ Icc a b, g z = 0 → deriv g z < 0) (ha : g a = 0) (hb : g b = 0) (hab : a ≤ b) :
    a = b := by
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  obtain ⟨l, r, har, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hg a (left_mem_Icc.2 hab)).hasDerivAt.tendsto_slope.eventually_lt_const
      (h a (left_mem_Icc.2 hab) ha) |> eventually_nhdsWithin_iff.1)
  obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min har.2 hlt : a < min r b)
  have hneg : ∀ x ∈ Ioc a p, g x < 0 := fun x hx => by
    have := hsub ⟨har.1.trans hx.1, hx.2.trans_lt (hp2.trans_le (min_le_left _ _))⟩
      (by simpa using hx.1.ne')
    simp only [slope_def_field, ha, sub_zero, div_lt_iff₀ (sub_pos.2 hx.1), zero_mul] at this
    exact this
  have hpb : p ≤ b := hp2.le.trans (min_le_right _ _)
  have hc : ContinuousOn g (Icc p b) := fun z hz =>
    (hg z ⟨hp1.le.trans hz.1, hz.2⟩).continuousAt.continuousWithinAt
  set S := Icc p b ∩ g ⁻¹' {0}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, ⟨hz, hz0⟩, hmin⟩ :=
    hS.exists_isMinOn ⟨b, ⟨hpb, le_rfl⟩, hb⟩ continuous_id.continuousOn
  simp only [mem_preimage, mem_singleton_iff] at hz0
  have hpz : p < z := lt_of_le_of_ne hz.1 fun e => by
    have := hneg p ⟨hp1, le_rfl⟩
    rw [e, hz0] at this
    exact lt_irrefl _ this
  obtain ⟨l', r', hzr, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hg z ⟨hp1.le.trans hz.1, hz.2⟩).hasDerivAt.tendsto_slope.eventually_lt_const
      (h z ⟨hp1.le.trans hz.1, hz.2⟩ hz0) |> eventually_nhdsWithin_iff.1)
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hpz hzr.1 : max p l' < z)
  have hy : 0 < g y := by
    have := hsub' ⟨(le_max_right _ _).trans_lt hy1, hy2.trans hzr.2⟩ (by simpa using hy2.ne)
    simp only [slope_def_field, hz0, sub_zero, div_lt_iff_of_neg (sub_neg.2 hy2), zero_mul] at this
    exact this
  have hpy : p < y := (le_max_left _ _).trans_lt hy1
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo hpy.le
    (hc.mono (Icc_subset_Icc_right (hy2.le.trans hz.2))) ⟨hneg p ⟨hp1, le_rfl⟩, hy⟩
  exact (hw.2.trans hy2).not_ge
    (hmin ⟨⟨hw.1.le, hw.2.le.trans (hy2.le.trans hz.2)⟩, by simpa using hw0⟩)

/-- A linear form on the plane is the sum of its values on the two axes. -/
lemma apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have e : (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The velocity of the rounded path. -/
def velocity (σ t : ℝ) : ℝ × ℝ :=
  (slope σ (cos (2 * π * t)) * (-(2 * π) * sin (2 * π * t)), rate σ * speed σ t)

lemma hasDerivAt_cap (t : ℝ) :
    HasDerivAt (fun u => cos (2 * π * u)) (-(2 * π) * sin (2 * π * t)) t := by
  simpa [mul_comm, mul_assoc, mul_left_comm] using ((hasDerivAt_id t).const_mul (2 * π)).cos

lemma hasDerivAt_path (σ t : ℝ) : HasDerivAt (path σ) (velocity σ t) t :=
  ((hasDerivAt_squeeze σ _).comp t (hasDerivAt_cap t)).prodMk (hasDerivAt_turning σ t)

lemma continuous_path (σ : ℝ) : Continuous (path σ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_path σ t).continuousAt

lemma norm_velocity_le (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (t : ℝ) : ‖velocity σ t‖ ≤ 8 := by
  obtain ⟨h1, h2⟩ := rate_mem hσ hσ'
  have hw : 0 ≤ slope σ (cos (2 * π * t)) := hσ.le.trans (le_slope (by linarith) _)
  refine max_le ?_ ?_ <;> simp only [velocity, Real.norm_eq_abs, abs_mul, abs_neg]
  · rw [abs_of_nonneg hw, abs_of_pos pi_pos, abs_two]
    nlinarith [abs_sin_le_one (2 * π * t), abs_nonneg (sin (2 * π * t)), pi_pos, pi_le_four,
      mul_nonneg (mul_nonneg two_pos.le pi_pos.le) (abs_nonneg (sin (2 * π * t))),
      slope_le_one (show σ ≤ 1 by linarith) (cos (2 * π * t))]
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ rate σ), abs_of_nonneg (speed_nonneg σ t)]
    nlinarith [smoothTransition.le_one (cos (2 * π * t) / σ), speed_nonneg σ t,
      show speed σ t ≤ 1 from smoothTransition.le_one _]

variable {Ψ : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}

/-- The partial derivative in the direction `v`. -/
def partialDeriv (Ψ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ Ψ x v

lemma contDiffOn_partialDeriv (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (partialDeriv Ψ v) V :=
  (hΨ.fderiv_of_isOpen hV (m := ∞) le_rfl).clm_apply contDiffOn_const

/-- The first derivative along the rounded path. -/
lemma hasDerivAt_comp_path (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) {t : ℝ}
    (ht : path σ t ∈ V) :
    HasDerivAt (Ψ ∘ path σ) (partialDeriv Ψ (1, 0) (path σ t) * (velocity σ t).1 +
      partialDeriv Ψ (0, 1) (path σ t) * (velocity σ t).2) t := by
  have h := (((hΨ.contDiffAt (hV.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    ).comp_hasDerivAt t (hasDerivAt_path σ t)
  refine h.congr_deriv ?_
  rw [apply_pair]
  simp only [partialDeriv]; ring

/-- The second derivative along the rounded path: a bounded part and the corner part. -/
lemma hasDerivAt_deriv_comp_path (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) {t : ℝ}
    (ht : path σ t ∈ V) :
    HasDerivAt (deriv (Ψ ∘ path σ))
      ((fderiv ℝ (partialDeriv Ψ (1, 0)) (path σ t) (velocity σ t) * (velocity σ t).1 +
        partialDeriv Ψ (1, 0) (path σ t) *
          (slope σ (cos (2 * π * t)) * (-(2 * π) ^ 2 * cos (2 * π * t))) +
        fderiv ℝ (partialDeriv Ψ (0, 1)) (path σ t) (velocity σ t) * (velocity σ t).2) +
        deriv smoothTransition (cos (2 * π * t) / σ) / σ * (-(2 * π) * sin (2 * π * t)) *
          (partialDeriv Ψ (0, 1) (path σ t) * rate σ + (1 - σ) *
            (2 * π * sin (2 * π * t)) * partialDeriv Ψ (1, 0) (path σ t))) t := by
  set x := cos (2 * π * t)
  have hd : ∀ v, HasDerivAt (fun u => partialDeriv Ψ v (path σ u))
      (fderiv ℝ (partialDeriv Ψ v) (path σ t) (velocity σ t)) t := fun v =>
    (((contDiffOn_partialDeriv hV hΨ v).contDiffAt (hV.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_path σ t)
  have hr : HasDerivAt (fun u => smoothTransition (cos (2 * π * u) / σ))
      (deriv smoothTransition (x / σ) * (-(2 * π) * sin (2 * π * t) / σ)) t :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_cap t).div_const σ)
  have hs : HasDerivAt (fun u => -(2 * π) * sin (2 * π * u)) (-(2 * π) ^ 2 * x) t := by
    refine ((((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul (-(2 * π))).congr_deriv ?_
    simp only [id_eq, mul_one, x]; ring
  have h1 : HasDerivAt (fun u => (velocity σ u).1) _ t :=
    ((hr.const_mul (1 - σ)).const_sub 1).mul hs
  have h2 : HasDerivAt (fun u => (velocity σ u).2) _ t := hr.const_mul (rate σ)
  have he : deriv (Ψ ∘ path σ) =ᶠ[𝓝 t] fun u =>
      partialDeriv Ψ (1, 0) (path σ u) * (velocity σ u).1 +
        partialDeriv Ψ (0, 1) (path σ u) * (velocity σ u).2 := by
    filter_upwards [((hV.preimage (continuous_path σ))).mem_nhds ht] with u hu
    exact (hasDerivAt_comp_path hV hΨ hu).deriv
  refine ((((hd (1, 0)).mul h1).add ((hd (0, 1)).mul h2)).congr_deriv ?_).congr_of_eventuallyEq he
  simp only [velocity, slope, speed, x]
  ring

/-- Where the first derivative vanishes on a corner, the transition is away from `0` and `1`. -/
lemma transition_mem {E B N r b C α c₁ : ℝ} (hσ : 0 ≤ σ) (hb : 0 < b) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hc₁h : c₁ ≤ 1 / 2) (hc₁α : c₁ ≤ π * α / (16 * C)) (hσc : σ ≤ 2 * c₁ * b / (π * C) / 2)
    (hr : r ∈ Icc (0 : ℝ) 1) (hN : N ∈ Icc (4 : ℝ) 8) (hB : B ∈ Icc b C)
    (hEα : π * α ≤ E) (hEC : E ≤ 2 * π * C) (hbal : E * (1 - (1 - σ) * r) = N * r * B) :
    c₁ ≤ r ∧ r ≤ 1 - 2 * c₁ * b / (π * C) / 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hN4, hN8⟩ := hN
  obtain ⟨hBb, hBC⟩ := hB
  have hπ := pi_pos
  have hα : 0 < π * α := by
    have := hc₁.trans_le hc₁α
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  have hE : 0 < E := hα.trans_le hEα
  have hlo : c₁ ≤ r := by
    by_contra hlt
    have h12 : r < 1 / 2 := (not_le.1 hlt).trans_le hc₁h
    have hw : 1 / 2 ≤ 1 - (1 - σ) * r := by nlinarith
    have h1 : π * α * (1 / 2) ≤ E * (1 - (1 - σ) * r) :=
      mul_le_mul hEα hw (by norm_num) hE.le
    have h2 : N * r * B ≤ 8 * r * C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hN8 hr0) hBC (hb.le.trans hBb) (by linarith)
    have h3 := (lt_div_iff₀ (show 0 < 16 * C by positivity)).1 ((not_le.1 hlt).trans_le hc₁α)
    nlinarith
  refine ⟨hlo, ?_⟩
  set c₂ := 2 * c₁ * b / (π * C)
  have h1 : 4 * c₁ * b ≤ N * r * B :=
    mul_le_mul (mul_le_mul hN4 hlo hc₁.le (by linarith)) hBb hb.le
      (mul_nonneg (by linarith) hr0)
  have hw0 : 0 ≤ 1 - (1 - σ) * r := by nlinarith
  have h2 : 4 * c₁ * b ≤ 2 * π * C * (1 - (1 - σ) * r) :=
    h1.trans (hbal ▸ mul_le_mul_of_nonneg_right hEC hw0)
  have h3 : c₂ ≤ 1 - (1 - σ) * r := (div_le_iff₀ (by positivity)).2 (by linarith)
  have : σ * r ≤ σ := mul_le_of_le_one_right hσ hr1
  linarith

/-- The corner part of the second derivative outweighs the bounded part. -/
lemma corner_dominates {R D M s u b CR r₀ : ℝ} (hσ : 0 < σ) (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀)
    (hR : |R| ≤ CR) (hu : |u| ≤ 1) (hs : 1 / 2 ≤ |s|) (hD : r₀ ≤ D) (hM : 4 * b ≤ M)
    (hσR : CR * σ < 2 * π * r₀ * b) :
    0 < u * R + D * (2 * π * s ^ 2) * M / σ := by
  have hs4 : 1 / 4 ≤ s ^ 2 := by
    have := mul_self_le_mul_self (by norm_num) hs
    rw [abs_mul_abs_self] at this
    linarith
  have h1 : 2 * π * r₀ * b ≤ D * (2 * π * s ^ 2) * M := by
    calc 2 * π * r₀ * b = r₀ * (2 * π * (1 / 4)) * (4 * b) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hD (by gcongr) (by positivity) (hr₀.trans hD))
        hM (by positivity) (mul_nonneg (hr₀.trans hD) (by positivity))
  have h2 : CR < D * (2 * π * s ^ 2) * M / σ := (lt_div_iff₀ hσ).2 (hσR.trans_le h1)
  have h3 : |u * R| ≤ CR := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg R) hu).trans hR
  linarith [(abs_le.1 h3).1]

/-- A point of the path with low cap is near an end, so the normal derivative keeps its sign. -/
lemma near_end {α ηp ηq : ℝ} {t : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (hσp : 2 * σ < ηp)
    (hσq : 2 * σ < ηq) (ht : |t| ≤ 1 / 4) (hxσ : cos (2 * π * t) ≤ σ) {F : ℝ × ℝ → ℝ}
    (hp : F (0, -1) ≠ 0) (hq : F (0, 1) ≠ 0) (hαp : α ≤ |F (0, -1)| / 2)
    (hαq : α ≤ |F (0, 1)| / 2)
    (hnp : dist (path σ t) (0, -1) < ηp → |F (path σ t) - F (0, -1)| < |F (0, -1)| / 2)
    (hnq : dist (path σ t) (0, 1) < ηq → |F (path σ t) - F (0, 1)| < |F (0, 1)| / 2) :
    α ≤ |F (path σ t)| ∧
      (0 < t ∧ 0 < sin (2 * π * t) ∧ (0 < F (path σ t) ↔ 0 < F (0, 1)) ∨
        t < 0 ∧ sin (2 * π * t) < 0 ∧ (0 < F (path σ t) ↔ 0 < F (0, -1))) := by
  have hπ := pi_pos
  have hend := le_abs_of_cos_le ht hxσ
  have hsq : |squeeze σ (cos (2 * π * t)) - 0| ≤ 2 * σ := by
    rw [sub_zero, abs_of_nonneg (squeeze_nonneg hσ (by linarith) (cos_nonneg_of_mem_Icc
      ⟨by nlinarith [abs_le.1 ht], by nlinarith [abs_le.1 ht]⟩))]
    exact squeeze_le hσ (by linarith) (cos_le_one _)
  set s := sin (2 * π * t)
  set P := path σ t with hP
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hend ht
    have hd : dist P (0, 1) < ηq := by
      rw [hP, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨hsq.trans_lt hσq, lt_of_le_of_lt ?_ hσq⟩
      show |turning σ t - 1| ≤ _
      rw [← turning_right hσ hσ']
      refine (abs_turning_sub_le hσ hσ' _ _).trans ?_
      rw [abs_of_nonpos (by linarith)]; linarith
    have h := abs_lt.1 (hnq hd)
    have hs0 : 0 < s := sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have hd1 : |F (0, 1)| / 2 ≤ |F P| := by
      linarith [abs_sub_abs_le_abs_sub (F (0, 1)) (F P), hnq hd,
        abs_sub_comm (F P) (F (0, 1))]
    exact ⟨hαq.trans hd1, .inl ⟨by nlinarith, hs0,
      ⟨fun h' => by
        rcases lt_or_gt_of_ne hq with hn | hn
        · rw [abs_of_neg hn] at h; linarith
        · exact hn,
       fun h' => by rw [abs_of_pos h'] at h; linarith⟩⟩⟩
  · rw [abs_of_neg ht0] at hend ht
    have hd : dist P (0, -1) < ηp := by
      rw [hP, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨hsq.trans_lt hσp, lt_of_le_of_lt ?_ hσp⟩
      show |turning σ t - -1| ≤ _
      rw [← turning_left σ]
      refine (abs_turning_sub_le hσ hσ' _ _).trans ?_
      rw [abs_of_nonneg (by linarith)]; linarith
    have h := abs_lt.1 (hnp hd)
    have hs0 : s < 0 := sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have hd1 : |F (0, -1)| / 2 ≤ |F P| := by
      linarith [abs_sub_abs_le_abs_sub (F (0, -1)) (F P), hnp hd,
        abs_sub_comm (F P) (F (0, -1))]
    exact ⟨hαp.trans hd1, .inr ⟨ht0, hs0,
      ⟨fun h' => by
        rcases lt_or_gt_of_ne hp with hn | hn
        · rw [abs_of_neg hn] at h; linarith
        · exact hn,
       fun h' => by rw [abs_of_pos h'] at h; linarith⟩⟩⟩

/-- At a critical point on the rounded path the second derivative has the sign of the corner,
given bounds on the function along the path. -/
theorem corner_estimate (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) {e : ℝ} (he : e = 1 ∨ e = -1)
    {t b C α ηp ηq c₁ c₂ r₀ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (hb0 : 0 < b) (hC : 1 ≤ C)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 2 ∧ c₁ ≤ π * α / (16 * C))
    (hc₂' : c₂ = 2 * c₁ * b / (π * C)) (hσc : σ ≤ c₂ / 2) (hσp : 2 * σ < ηp) (hσq : 2 * σ < ηq)
    (hσb : π * C * σ < 2 * b) (hr₀ : 0 < r₀)
    (hσR : (8 * C * 8 + C * (2 * π) ^ 2 + 8 * C * 8) * σ < 2 * π * r₀ * b)
    (hr₀Y : ∀ y ∈ Icc (0 : ℝ) 1, c₁ ≤ smoothTransition y → smoothTransition y ≤ 1 - c₂ / 2 →
      r₀ ≤ deriv smoothTransition y)
    (ht : |t| ≤ 1 / 4) (hPV : path σ t ∈ V) (hD2 : b ≤ e * partialDeriv Ψ (0, 1) (path σ t))
    (hD1C : |partialDeriv Ψ (1, 0) (path σ t)| ≤ C)
    (hD2C : |partialDeriv Ψ (0, 1) (path σ t)| ≤ C)
    (hD1' : ‖fderiv ℝ (partialDeriv Ψ (1, 0)) (path σ t)‖ ≤ C)
    (hD2' : ‖fderiv ℝ (partialDeriv Ψ (0, 1)) (path σ t)‖ ≤ C)
    (hp : partialDeriv Ψ (1, 0) (0, -1) ≠ 0) (hq : partialDeriv Ψ (1, 0) (0, 1) ≠ 0)
    (hαp : α ≤ |partialDeriv Ψ (1, 0) (0, -1)| / 2)
    (hαq : α ≤ |partialDeriv Ψ (1, 0) (0, 1)| / 2)
    (hnp : dist (path σ t) (0, -1) < ηp →
      |partialDeriv Ψ (1, 0) (path σ t) - partialDeriv Ψ (1, 0) (0, -1)| <
        |partialDeriv Ψ (1, 0) (0, -1)| / 2)
    (hnq : dist (path σ t) (0, 1) < ηq →
      |partialDeriv Ψ (1, 0) (path σ t) - partialDeriv Ψ (1, 0) (0, 1)| <
        |partialDeriv Ψ (1, 0) (0, 1)| / 2)
    (h0 : deriv (Ψ ∘ path σ) t = 0) :
    0 < -(e * sin (2 * π * t)) * deriv (deriv (Ψ ∘ path σ)) t ∧ t ≠ 0 ∧
      (0 < e * sin (2 * π * t) → 0 < t ∧ 0 < partialDeriv Ψ (1, 0) (0, 1) ∨
        t < 0 ∧ 0 < partialDeriv Ψ (1, 0) (0, -1)) := by
  set D₁ := partialDeriv Ψ (1, 0) with hD₁
  set D₂ := partialDeriv Ψ (0, 1) with hD₂
  set CR := 8 * C * 8 + C * (2 * π) ^ 2 + 8 * C * 8
  set x := cos (2 * π * t) with hx
  set s := sin (2 * π * t) with hs
  set P := path σ t with hP
  set r := smoothTransition (x / σ) with hr
  set N := rate σ
  obtain ⟨hN4, hN8⟩ := rate_mem hσ hσ'
  have hπ := pi_pos
  have hrN : 0 ≤ r ∧ r ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have heq : D₁ P * (slope σ x * (-(2 * π) * s)) + D₂ P * (N * r) = 0 := by
    rw [← h0, (hasDerivAt_comp_path hV hΨ hPV).deriv]; rfl
  have hbal : e * D₁ P * (2 * π * s) * slope σ x = N * r * (e * D₂ P) := by
    linear_combination -e * heq
  have hx0 : 0 ≤ x := cos_nonneg_of_mem_Icc
    ⟨by nlinarith [abs_le.1 ht], by nlinarith [abs_le.1 ht]⟩
  have hes : |e * D₁ P * (2 * π * s)| = |D₁ P| * (2 * π * |s|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hπ,
      show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
  have h2s' : 2 * π * |s| ≤ 2 * π :=
    mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hxσ : x < σ := by
    by_contra hge
    rw [slope_of_le hσ (not_lt.1 hge),
      show r = 1 from smoothTransition.one_of_one_le ((one_le_div hσ).2 (not_lt.1 hge))] at hbal
    have h1 : e * D₁ P * (2 * π * s) ≤ C * (2 * π) :=
      (le_abs_self _).trans
        (hes.le.trans (mul_le_mul hD1C h2s' (by positivity) (by linarith)))
    have h2 := mul_le_mul_of_nonneg_right h1 hσ.le
    have h3 := mul_le_mul hN4 hD2 hb0.le (le_trans (by norm_num) hN4)
    rw [mul_one] at hbal
    linarith only [h2, h3, hbal, hσb]
  have hs2 : 1 / 2 ≤ |s| := by
    nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_abs s, abs_nonneg s]
  obtain ⟨hα1, hside⟩ := near_end hσ hσ' hσp hσq ht hxσ.le hp hq hαp hαq hnp hnq
  have hw0 : 0 < slope σ x := hσ.trans_le (le_slope (by linarith) x)
  have hE : 0 ≤ e * D₁ P * (2 * π * s) :=
    nonneg_of_mul_nonneg_left
      (hbal ▸ mul_nonneg (mul_nonneg (by linarith) hrN.1) (hb0.le.trans hD2)) hw0
  have hE' : e * D₁ P * (2 * π * s) = |D₁ P| * (2 * π * |s|) := (abs_of_nonneg hE).symm.trans hes
  have h2s : π ≤ 2 * π * |s| :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hs2 two_pi_pos.le)
  have he2 : e * D₂ P ≤ C := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
    exact hD2C
  obtain ⟨hlo, hhi⟩ := transition_mem hσ.le hb0 (by linarith) hc₁ hc₁'.1 hc₁'.2
    (hc₂' ▸ hσc) hrN ⟨hN4, hN8⟩ ⟨hD2, he2⟩
    ((le_of_eq (mul_comm π α)).trans ((mul_le_mul hα1 h2s hπ.le (abs_nonneg _)).trans hE'.ge))
    (hE'.le.trans ((mul_le_mul hD1C h2s' (by positivity) (by linarith)).trans_eq (mul_comm _ _)))
    hbal
  have hy : r₀ ≤ deriv smoothTransition (x / σ) :=
    hr₀Y _ ⟨div_nonneg hx0 hσ.le, (div_le_one hσ).2 hxσ.le⟩ hlo (hc₂' ▸ hhi)
  -- the corner part outweighs the rest
  rw [(hasDerivAt_deriv_comp_path hV hΨ hPV).deriv]
  set R := fderiv ℝ D₁ P (velocity σ t) * (velocity σ t).1 +
      D₁ P * (slope σ x * (-(2 * π) ^ 2 * x)) +
      fderiv ℝ D₂ P (velocity σ t) * (velocity σ t).2
  have hv := norm_velocity_le hσ hσ' t
  have hfd : ∀ L : ℝ × ℝ →L[ℝ] ℝ, ‖L‖ ≤ C → |L (velocity σ t)| ≤ 8 * C := fun L hL => by
    rw [← Real.norm_eq_abs]
    exact (L.le_of_opNorm_le hL _).trans
      ((mul_le_mul_of_nonneg_left hv (by linarith)).trans_eq (mul_comm _ _))
  have hR : |R| ≤ CR := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul (hfd _ hD1') ((norm_fst_le _).trans hv) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (2 * π)),
        abs_of_pos hw0, abs_of_nonneg hx0]
      refine mul_le_mul hD1C ?_ (by positivity) (by linarith)
      exact (mul_le_of_le_one_left (by positivity) (slope_le_one (by linarith) x)).trans
        (mul_le_of_le_one_right (sq_nonneg _) (cos_le_one _))
    · rw [abs_mul]
      exact mul_le_mul (hfd _ hD2') ((norm_snd_le _).trans hv) (abs_nonneg _) (by positivity)
  have hmain : 4 * b ≤ e * D₂ P * N + (1 - σ) * (e * D₁ P * (2 * π * s)) := by
    have h1 := mul_le_mul hD2 hN4 (by norm_num) (hb0.le.trans hD2)
    have h2 : 0 ≤ (1 - σ) * (e * D₁ P * (2 * π * s)) := mul_nonneg (by linarith) hE
    linarith
  refine ⟨?_, ?_, fun hes' => ?_⟩
  · have hu : |-(e * s)| ≤ 1 := by
      rw [abs_neg, abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
      exact abs_sin_le_one _
    refine (corner_dominates hσ hb0.le hr₀.le hR hu hs2 hy hmain hσR).trans_eq ?_
    ring
  · rintro rfl
    simp [hs] at hs2
    linarith
  · have h2 : 0 < e * D₁ P * (2 * π * s) :=
      hE' ▸ mul_pos (hα.trans_le hα1) (hπ.trans_le h2s)
    have h3 : 0 < D₁ P := by
      have h4 : 0 < D₁ P * (e * s) * (2 * π) := by linarith
      exact (mul_pos_iff_of_pos_right hes').1 ((mul_pos_iff_of_pos_right (by positivity)).1 h4)
    exact hside.imp (fun h => ⟨h.1, h.2.2.1 h3⟩) fun h => ⟨h.1, h.2.2.1 h3⟩

/-- If the second derivative at each critical point of the cap has the sign of the corner, there
is at most one maximum on the cap, at a corner that is one. -/
lemma corner_count {f : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1) {P Q : Prop}
    (hc : ∀ t, |t| ≤ 1 / 4 → ContinuousAt f t)
    (hd : ∀ t, |t| ≤ 1 / 4 → DifferentiableAt ℝ (deriv f) t)
    (key : ∀ t, |t| ≤ 1 / 4 → deriv f t = 0 →
      0 < -(e * sin (2 * π * t)) * deriv (deriv f) t ∧ t ≠ 0 ∧
        (0 < e * sin (2 * π * t) → 0 < t ∧ P ∨ t < 0 ∧ Q)) :
    {t | |t| ≤ 1 / 4 ∧ IsLocalMax f t}.Subsingleton ∧
      ({t | |t| ≤ 1 / 4 ∧ IsLocalMax f t}.Nonempty → e = 1 ∧ P ∨ e = -1 ∧ Q) := by
  -- the sign of the sine is that of the parameter
  have hsin : ∀ t, |t| ≤ 1 / 4 → (0 < e * sin (2 * π * t) ↔ 0 < e * t) := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    rcases lt_trichotomy t 0 with h | rfl | h
    · have hs := sin_neg_of_neg_of_neg_pi_lt (x := 2 * π * t)
        (mul_neg_of_pos_of_neg two_pi_pos h) (by nlinarith [pi_pos])
      rcases he with rfl | rfl <;> constructor <;> intro <;> linarith
    · simp
    · have hs := sin_pos_of_pos_of_lt_pi (x := 2 * π * t) (mul_pos two_pi_pos h)
        (by nlinarith [pi_pos])
      rcases he with rfl | rfl <;> constructor <;> intro <;> linarith
  have hneg : ∀ t, |t| ≤ 1 / 4 → IsLocalMax f t → 0 < e * sin (2 * π * t) := fun t ht h => by
    obtain ⟨h1, -, -⟩ := key t ht h.deriv_eq_zero
    by_contra hle
    have hpos : 0 < deriv (deriv f) t :=
      pos_of_mul_pos_right h1 (by linarith only [not_lt.1 hle])
    have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero (hc t ht)
    have heq : f =ᶠ[𝓝 t] fun _ => f t := by
      filter_upwards [h, hmin] with y h₁ h₂ using le_antisymm h₁ h₂
    rw [heq.deriv.deriv_eq] at hpos
    simp at hpos
  have hle : ∀ t u, |t| ≤ 1 / 4 → IsLocalMax f t → |u| ≤ 1 / 4 → IsLocalMax f u → t ≤ u →
      t = u := fun t u ht hmt hu hmu htu => by
    have hin : ∀ z ∈ Icc t u, |z| ≤ 1 / 4 := fun z hz =>
      abs_le.2 ⟨(abs_le.1 ht).1.trans hz.1, hz.2.trans (abs_le.1 hu).2⟩
    refine eq_of_zeros_descending (fun z hz => hd z (hin z hz)) (fun z hz h0 => ?_)
      hmt.deriv_eq_zero hmu.deriv_eq_zero htu
    have h1 := (key z (hin z hz) h0).1
    have hez : 0 < e * sin (2 * π * z) := (hsin z (hin z hz)).2 <| by
      have h2 := (hsin t ht).1 (hneg t ht hmt)
      have h3 := (hsin u hu).1 (hneg u hu hmu)
      rcases he with rfl | rfl <;> linarith [hz.1, hz.2]
    exact neg_of_mul_neg_right (a := e * sin (2 * π * z)) (by linarith only [h1]) hez.le
  refine ⟨fun t ⟨ht, hmt⟩ u ⟨hu, hmu⟩ => ?_, fun ⟨t, ht, hmax⟩ => ?_⟩
  · rcases le_total t u with h | h
    exacts [hle t u ht hmt hu hmu h, (hle u t hu hmu ht hmt h).symm]
  · have hs := hneg t ht hmax
    have het := (hsin t ht).1 hs
    rcases (key t ht hmax.deriv_eq_zero).2.2 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨he.resolve_right fun h => by subst h; linarith, h2⟩
    · exact .inr ⟨he.resolve_left fun h => by subst h; linarith, h2⟩

/-- On the rounded path of small `σ` the function has only simple critical points, and a maximum
only at a corner that is one: at most one. -/
theorem exists_small (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hseg : ∀ θ ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), θ) ∈ V) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hmono : ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < e * fderiv ℝ Ψ (0, θ) (0, 1))
    (hp : fderiv ℝ Ψ (0, -1) (1, 0) ≠ 0) (hq : fderiv ℝ Ψ (0, 1) (1, 0) ≠ 0) :
    ∃ σ, 0 < σ ∧ σ ≤ 1 / 2 ∧ (∀ t, |t| ≤ 1 / 4 → path σ t ∈ V) ∧
      (∀ t, |t| ≤ 1 / 4 → deriv (Ψ ∘ path σ) t = 0 →
        deriv (deriv (Ψ ∘ path σ)) t ≠ 0) ∧
      {t | |t| ≤ 1 / 4 ∧ IsLocalMax (Ψ ∘ path σ) t}.Subsingleton ∧
      ({t | |t| ≤ 1 / 4 ∧ IsLocalMax (Ψ ∘ path σ) t}.Nonempty →
        e = 1 ∧ 0 < fderiv ℝ Ψ (0, 1) (1, 0) ∨ e = -1 ∧ 0 < fderiv ℝ Ψ (0, -1) (1, 0)) := by
  set D₁ := partialDeriv Ψ (1, 0) with hD₁
  set D₂ := partialDeriv Ψ (0, 1) with hD₂
  have hD : ∀ v, ContDiffOn ℝ ∞ (partialDeriv Ψ v) V := contDiffOn_partialDeriv hV hΨ
  -- a tube round the segment
  set W := V ∩ (fun x => e * D₂ x) ⁻¹' Ioi 0
  have hW : IsOpen W :=
    ((continuousOn_const.mul (hD (0, 1)).continuousOn).isOpen_inter_preimage hV isOpen_Ioi)
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_cthickening_subset_open hW <| by
      rintro ⟨x, θ⟩ ⟨hx, hθ⟩
      obtain rfl : x = 0 := hx
      exact ⟨hseg θ hθ, hmono θ hθ⟩
  set K := Metric.cthickening δ (({(0 : ℝ)} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_singleton.prod isCompact_Icc).cthickening
  have hKV : K ⊆ V := fun x hx => (hδW hx).1
  have hK0 : K.Nonempty := ⟨(0, 1), Metric.self_subset_cthickening _ ⟨rfl, by norm_num⟩⟩
  -- bounds on it
  obtain ⟨x₀, hx₀, hb⟩ := hK.exists_isMinOn hK0
    (continuousOn_const.mul ((hD (0, 1)).continuousOn.mono hKV) : ContinuousOn
      (fun x => e * D₂ x) K)
  set b := e * D₂ x₀
  have hb0 : 0 < b := (hδW hx₀).2
  have hbd : ∀ v, ∃ C, ∀ x ∈ K, |partialDeriv Ψ v x| ≤ C ∧
      ‖fderiv ℝ (partialDeriv Ψ v) x‖ ≤ C := fun v => by
    obtain ⟨C₁, h₁⟩ := hK.exists_bound_of_continuousOn ((hD v).continuousOn.mono hKV)
    obtain ⟨C₂, h₂⟩ := hK.exists_bound_of_continuousOn
      (((hD v).continuousOn_fderiv_of_isOpen hV (by simp)).mono hKV)
    exact ⟨max C₁ C₂, fun x hx => ⟨(h₁ x hx).trans (le_max_left _ _),
      (h₂ x hx).trans (le_max_right _ _)⟩⟩
  obtain ⟨C₁, hC₁⟩ := hbd (1, 0)
  obtain ⟨C₂, hC₂⟩ := hbd (0, 1)
  set C := max (max C₁ C₂) 1
  have hC : 1 ≤ C := le_max_right _ _
  have hbC : b ≤ C := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
    exact (hC₂ x₀ hx₀).1.trans ((le_max_right _ _).trans (le_max_left _ _))
  -- the two ends
  have hnear : ∀ θ ∈ Icc (-1 : ℝ) 1, D₁ (0, θ) ≠ 0 → ∃ η > 0, ∀ x, dist x (0, θ) < η →
      |D₁ x - D₁ (0, θ)| < |D₁ (0, θ)| / 2 := fun θ hθ hne => by
    have hc := ((hD (1, 0)).continuousOn.continuousAt (hV.mem_nhds (hseg θ hθ)))
    exact Metric.continuousAt_iff.1 hc _ (half_pos (abs_pos.2 hne)) |>.imp fun η h =>
      ⟨h.1, fun x hx => by simpa [Real.dist_eq] using h.2 hx⟩
  obtain ⟨ηp, hηp, hnp⟩ := hnear (-1) (by norm_num) hp
  obtain ⟨ηq, hηq, hnq⟩ := hnear 1 (by norm_num) hq
  set α := min (|D₁ (0, -1)| / 2) (|D₁ (0, 1)| / 2)
  have hα : 0 < α := lt_min (half_pos (abs_pos.2 hp)) (half_pos (abs_pos.2 hq))
  -- the values of the transition at a critical point
  set c₁ := min (1 / 2) (π * α / (16 * C))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  set c₂ := 2 * c₁ * b / (π * C)
  have hc₂ : 0 < c₂ := by positivity
  set Y := {y ∈ Icc (0 : ℝ) 1 | c₁ ≤ smoothTransition y ∧ smoothTransition y ≤ 1 - c₂ / 2}
  have hY : IsCompact Y := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter ((isClosed_le continuous_const smoothTransition.continuous).inter
      (isClosed_le smoothTransition.continuous continuous_const))) fun y hy => hy.1
  obtain ⟨r₀, hr₀, hr₀Y⟩ : ∃ r₀ > (0 : ℝ), ∀ y ∈ Y, r₀ ≤ deriv smoothTransition y :=
    hY.exists_forall_le' ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
      fun y ⟨hy, h1, h2⟩ => by
        refine deriv_smoothTransition_pos (lt_of_le_of_ne hy.1 fun h => ?_)
          (lt_of_le_of_ne hy.2 fun h => ?_)
        · rw [← h, smoothTransition.zero] at h1; linarith
        · rw [h, smoothTransition.one] at h2; linarith
  set CR := 8 * C * 8 + C * (2 * π) ^ 2 + 8 * C * 8
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ > (0 : ℝ), σ ≤ 1 / 2 ∧ 2 * σ ≤ δ ∧ 2 * σ < ηp ∧ 2 * σ < ηq ∧
      π * C * σ < 2 * b ∧ σ ≤ c₂ / 2 ∧ CR * σ < 2 * π * r₀ * b := by
    have : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ 1 / 2 ∧ 2 * σ ≤ δ ∧ 2 * σ < ηp ∧ 2 * σ < ηq ∧
        π * C * σ < 2 * b ∧ σ ≤ c₂ / 2 ∧ CR * σ < 2 * π * r₀ * b := by
      have h : ∀ k m : ℝ, 0 < m → ∀ᶠ σ in 𝓝[>] (0 : ℝ), k * σ < m := fun k m hm =>
        nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually_lt
          continuousAt_const (by simpa using hm))
      filter_upwards [h 2 1 one_pos, h 2 δ hδ, h 2 ηp hηp, h 2 ηq hηq,
        h (π * C) (2 * b) (by positivity), h 2 c₂ hc₂, h CR (2 * π * r₀ * b) (by positivity)]
        with σ a₁ a₂ a₃ a₄ a₅ a₆ a₇
      exact ⟨by linarith, a₂.le, a₃, a₄, a₅, by linarith, a₇⟩
    obtain ⟨σ, hσ, hpos⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨σ, hpos, hσ⟩
  obtain ⟨hσ', hσδ, hσp, hσq, hσb, hσc, hσR⟩ := hσs
  have hmem : ∀ t, |t| ≤ 1 / 4 → path σ t ∈ K := fun t ht => by
    have hcos : 0 ≤ cos (2 * π * t) := cos_nonneg_of_mem_Icc
      ⟨by nlinarith [pi_pos, abs_le.1 ht], by nlinarith [pi_pos, abs_le.1 ht]⟩
    refine Metric.mem_cthickening_of_dist_le _ (0, turning σ t) _ _
      ⟨rfl, turning_mem hσ hσ' ht⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [path, sub_zero, sub_self, abs_zero, max_le_iff]
    exact ⟨(abs_of_nonneg (squeeze_nonneg hσ (by linarith) hcos)).le.trans
      ((squeeze_le hσ (by linarith) (cos_le_one _)).trans hσδ), hδ.le⟩
  -- the sign of the second derivative at a critical point
  have key : ∀ t, |t| ≤ 1 / 4 → deriv (Ψ ∘ path σ) t = 0 →
      0 < -(e * sin (2 * π * t)) * deriv (deriv (Ψ ∘ path σ)) t ∧ t ≠ 0 ∧
        (0 < e * sin (2 * π * t) → 0 < t ∧ 0 < D₁ (0, 1) ∨ t < 0 ∧ 0 < D₁ (0, -1)) := fun t ht =>
    corner_estimate hV hΨ he hσ hσ' hb0 hC hα hc₁ ⟨min_le_left _ _, min_le_right _ _⟩ rfl hσc
      hσp hσq hσb hr₀ hσR (fun y hy h₁ h₂ => hr₀Y y ⟨hy, h₁, h₂⟩) ht (hKV (hmem t ht))
      (hb (hmem t ht)) ((hC₁ _ (hmem t ht)).1.trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hC₂ _ (hmem t ht)).1.trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((hC₁ _ (hmem t ht)).2.trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hC₂ _ (hmem t ht)).2.trans ((le_max_right _ _).trans (le_max_left _ _)))
      hp hq (min_le_left _ _) (min_le_right _ _) (hnp _) (hnq _)
  obtain ⟨hsub, hside⟩ := corner_count he
    (fun t ht => (hasDerivAt_comp_path hV hΨ (hKV (hmem t ht))).continuousAt)
    (fun t ht => (hasDerivAt_deriv_comp_path hV hΨ (hKV (hmem t ht))).differentiableAt) key
  refine ⟨σ, hσ, hσ', fun t ht => hKV (hmem t ht), fun t ht h0 h2 => ?_, hsub, hside⟩
  have := (key t ht h0).1
  rw [h2, mul_zero] at this
  exact lt_irrefl _ this

end Canon.CornerProfile

end

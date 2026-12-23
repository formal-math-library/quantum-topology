import Canon.Other.Proofs.Lemmas.Analysis.CircleSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.RadialScale
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A strip wrapped round a disc

An injective smooth map of the strip `|im z| < 4` takes an ellipse to the unit disc, carries
finitely many given directions from rays in the upper left quadrant, and reads right of
`re z = 1/2` as polar coordinates: the radius grows slowly with `re z`, the angle depends on
`im z` only and stays just past a chosen direction.

## Main results

* `Canon.exists_wrappedStrip`
-/

noncomputable section

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate ContDiff InnerProductSpace Real

namespace Canon

/-- The strip of a fan. -/
private def fanStrip : Set ℂ := {z | |z.im| < 4}

private theorem isOpen_fanStrip : IsOpen fanStrip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

private theorem bijective_of_injective {L : ℂ →L[ℝ] ℂ} (h : Injective L) : Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective (K := ℝ) (f := (L : ℂ →ₗ[ℝ] ℂ))).1 h⟩

/-- The cutoff from the linear part to the polar part. -/
private def fanCutoff (y : ℝ) : ℝ := Real.smoothTransition (4 * y - 1)

private theorem contDiff_fanCutoff : ContDiff ℝ ∞ fanCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem fanCutoff_of_le {y : ℝ} (h : y ≤ 1 / 4) : fanCutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem fanCutoff_of_half_le {y : ℝ} (h : 1 / 2 ≤ y) : fanCutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem fanCutoff_mem (y : ℝ) : fanCutoff y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem monotone_fanCutoff : Monotone fanCutoff :=
  Real.smoothTransition.monotone.comp fun a b h => by linarith

/-- The rate of the imaginary part, `1` on the left and the real part on the right. -/
private def fanRate (y : ℝ) : ℝ := 1 + fanCutoff y * (y - 1)

private theorem fanRate_bounds (y : ℝ) :
    0 < fanRate y ∧ (1 / 4 ≤ y → fanRate y ≤ 4 * y) ∧ fanRate y ≤ 1 + |y| := by
  obtain ⟨h0, h1⟩ := fanCutoff_mem y
  simp only [fanRate]
  rcases le_or_gt y (1 / 4) with h | h
  · rw [fanCutoff_of_le h, zero_mul, add_zero]
    exact ⟨one_pos, fun h' => by linarith, by linarith [abs_nonneg y]⟩
  · exact ⟨by nlinarith, fun _ => by nlinarith, by
      rw [abs_of_pos (by linarith)]; nlinarith⟩

/-- The first step: the strip sheared into a cone. -/
private def fanShear (z : ℂ) : ℂ := z.re + (z.im / 20 * fanRate z.re : ℝ) * I

private theorem fanShear_re (z : ℂ) : (fanShear z).re = z.re := by simp [fanShear]

private theorem fanShear_im (z : ℂ) : (fanShear z).im = z.im / 20 * fanRate z.re := by
  simp [fanShear]

private theorem contDiff_fanShear : ContDiff ℝ ∞ fanShear :=
  (ofRealCLM.contDiff.comp reCLM.contDiff).add ((ofRealCLM.contDiff.comp
    ((imCLM.contDiff.div_const _).mul (contDiff_const.add
      ((contDiff_fanCutoff.comp reCLM.contDiff).mul (reCLM.contDiff.sub contDiff_const))))).mul
        contDiff_const)

private theorem bijective_fderiv_fanShear (z : ℂ) : Bijective (fderiv ℝ fanShear z) := by
  have hr : ContDiff ℝ ∞ fanRate :=
    contDiff_const.add (contDiff_fanCutoff.mul (contDiff_id.sub contDiff_const))
  have hrd := (hr.differentiable (by simp) z.re).hasDerivAt
  have hg : HasFDerivAt (fun w : ℂ => w.im / 20 * fanRate w.re)
      ((z.im / 20) • deriv fanRate z.re • reCLM + fanRate z.re • (1 / 20 : ℝ) • imCLM) z := by
    have h1 : HasFDerivAt (fun w : ℂ => w.im / 20) ((1 / 20 : ℝ) • imCLM) z :=
      ((1 / 20 : ℝ) • imCLM).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp; ring)
    exact h1.mul (hrd.comp_hasFDerivAt z reCLM.hasFDerivAt)
  have hf := (ofRealCLM.hasFDerivAt.comp z reCLM.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp z hg).mul_const I)
  refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have hv' := (DFunLike.congr_fun hf.fderiv v).symm.trans hv
  simp [Complex.ext_iff] at hv'
  obtain ⟨hre, him⟩ := hv'
  rw [hre] at him
  exact Complex.ext hre (by simpa [(fanRate_bounds z.re).1.ne'] using him)

private theorem injective_fanShear : Injective fanShear := fun z w h => by
  have hre : z.re = w.re := by simpa [fanShear_re] using congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [fanShear_im, fanShear_im, hre] at him
  exact Complex.ext hre (by
    linarith [mul_right_cancel₀ (fanRate_bounds w.re).1.ne' him])

/-- The part of the plane in which the second step is a chart. -/
private def fanCone : Set ℂ := {w | w.re < 1 / 4 ∨ |w.im| < w.re}

private theorem fanShear_mem {z : ℂ} (hz : z ∈ fanStrip) : fanShear z ∈ fanCone := by
  rcases lt_or_ge z.re (1 / 4) with h | h
  · exact Or.inl (by rwa [fanShear_re])
  · refine Or.inr ?_
    obtain ⟨h0, h1, -⟩ := fanRate_bounds z.re
    rw [fanShear_re, fanShear_im, abs_mul, abs_div, abs_of_pos h0]
    norm_num
    nlinarith [h1 h, show |z.im| < 4 from hz, abs_nonneg z.im]

/-- The factor of the second step. -/
private def fanStretch (w : ℂ) : ℝ := 1 + fanCutoff w.re * (2 * w.re / ‖w‖ - 1)

private theorem one_lt_two_mul_re_div {w : ℂ} (h : |w.im| < w.re) : 1 < 2 * w.re / ‖w‖ := by
  have h0 : 0 < w.re := (abs_nonneg _).trans_lt h
  rw [one_lt_div (norm_pos_iff.2 fun e => by simp [e] at h0)]
  have := norm_le_abs_re_add_abs_im w
  rw [abs_of_pos h0] at this
  linarith

private theorem fanStretch_bounds {w : ℂ} (hw : w ∈ fanCone) :
    1 ≤ fanStretch w ∧ ‖w‖ * fanStretch w ≤ ‖w‖ + 2 * |w.re| ∧
      (w.re ≤ 1 / 4 → fanStretch w = 1) := by
  obtain ⟨h0, h1⟩ := fanCutoff_mem w.re
  rcases le_or_gt w.re (1 / 4) with h | h
  · simp [fanStretch, fanCutoff_of_le h]
  rcases hw with hw | hw
  · linarith
  have h2 := one_lt_two_mul_re_div hw
  refine ⟨?_, ?_, fun h' => absurd h' h.not_ge⟩
  · simp only [fanStretch]; nlinarith
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by simp [e] at h; linarith
    have e : ‖w‖ * (2 * w.re / ‖w‖) = 2 * w.re := mul_div_cancel₀ _ hn
    simp only [fanStretch]
    rw [abs_of_pos (by linarith : 0 < w.re)]
    nlinarith [norm_nonneg w]

/-- The second step: the cone stretched along its rays. -/
private def fanPush (w : ℂ) : ℂ := fanStretch w • w

private theorem contDiffAt_fanStretch {w : ℂ} :
    ContDiffAt ℝ ∞ fanStretch w := by
  by_cases h : w.re < 1 / 4
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with v hv
    simp [fanStretch, fanCutoff_of_le (le_of_lt hv)]
  have hne : w ≠ 0 := fun e => h (by simp [e])
  exact contDiffAt_const.add ((contDiff_fanCutoff.contDiffAt.comp w
    reCLM.contDiff.contDiffAt).mul (((contDiffAt_const.mul reCLM.contDiff.contDiffAt).div
      (contDiffAt_norm ℝ hne) (norm_ne_zero_iff.2 hne)).sub contDiffAt_const))

private theorem bijective_fderiv_fanPush {w : ℂ} (hw : w ∈ fanCone) :
    Bijective (fderiv ℝ fanPush w) := by
  by_cases h : w.re < 1 / 4
  · have he : fanPush =ᶠ[𝓝 w] id := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with v hv
      simp [fanPush, fanStretch, fanCutoff_of_le (le_of_lt hv)]
    rw [he.fderiv_eq, fderiv_id]
    exact Function.bijective_id
  have hne : w ≠ 0 := fun e => h (by simp [e])
  have hcone := one_lt_two_mul_re_div (hw.resolve_left h)
  have hd := ((contDiffAt_fanStretch (w := w)).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt fanPush _ w := hd.smul (hasFDerivAt_id (𝕜 := ℝ) w)
  -- along the ray the factor does not fall
  have hray : 0 ≤ fderiv ℝ fanStretch w w := by
    have h1 : HasDerivAt (fun τ : ℝ => τ • w) w 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
    have h2 := (by simpa using hd : HasFDerivAt fanStretch (fderiv ℝ fanStretch w)
      ((1 : ℝ) • w)).comp_hasDerivAt (1 : ℝ) h1
    have h3 : (fun τ : ℝ => fanStretch (τ • w)) =ᶠ[𝓝 1]
        fun τ => 1 + fanCutoff (τ * w.re) * (2 * w.re / ‖w‖ - 1) := by
      filter_upwards [Ioi_mem_nhds one_pos] with τ hτ
      rw [fanStretch, norm_smul, Real.norm_of_nonneg (le_of_lt hτ), show (τ • w).re = τ * w.re by
        simp, mul_left_comm, mul_div_mul_left _ _ (ne_of_gt hτ)]
    have h4 := ((((contDiff_fanCutoff.differentiable (by simp) (1 * w.re)).hasDerivAt).comp
      (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).mul_const w.re)).mul_const
        (2 * w.re / ‖w‖ - 1)).const_add 1
    rw [(h2.congr_of_eventuallyEq h3.symm).unique h4]
    have := monotone_fanCutoff.deriv_nonneg (x := 1 * w.re)
    have : (0 : ℝ) ≤ w.re := by linarith [not_lt.1 h]
    have : (0 : ℝ) ≤ 2 * w.re / ‖w‖ - 1 := by linarith
    positivity
  have hpos := (fanStretch_bounds hw).1
  refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have hv' := (DFunLike.congr_fun hf.fderiv v).symm.trans hv
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hv'
  set c := fderiv ℝ fanStretch w v with hc
  have hv'' : v = (-c / fanStretch w) • w := by
    rw [div_eq_inv_mul, mul_smul, neg_smul, eq_inv_smul_iff₀ (by linarith)]
    exact eq_neg_of_add_eq_zero_left hv'
  have hcc : c = -c / fanStretch w * fderiv ℝ fanStretch w w := by
    conv_lhs => rw [hc, hv'', map_smul, smul_eq_mul]
  have : c = 0 := by
    field_simp at hcc
    nlinarith [mul_self_nonneg c]
  rw [hv'', this, neg_zero, zero_div, zero_smul]

private theorem injOn_fanPush : InjOn fanPush fanCone := by
  suffices key : ∀ a ∈ fanCone, ∀ b ∈ fanCone, fanPush a = fanPush b → a.re ≤ b.re → a = b by
    intro a ha b hb h
    rcases le_total a.re b.re with h' | h'
    exacts [key a ha b hb h h', (key b hb a ha h.symm h').symm]
  intro a ha b hb h hab
  obtain ⟨ha1, -, ha2⟩ := fanStretch_bounds ha
  obtain ⟨hb1, -, hb2⟩ := fanStretch_bounds hb
  rcases le_or_gt b.re (1 / 4) with hb' | hb'
  · simpa [fanPush, ha2 (hab.trans hb'), hb2 hb'] using h
  set τ := fanStretch b / fanStretch a
  have hτ : 0 < τ := div_pos (by linarith) (by linarith)
  have ea : a = τ • b := by
    simp only [fanPush] at h
    rw [show τ = (fanStretch a)⁻¹ * fanStretch b from div_eq_inv_mul _ _, mul_smul, ← h,
      inv_smul_smul₀ (by linarith)]
  have hre : a.re = τ * b.re := by rw [ea]; simp
  have hτ1 : τ ≤ 1 := by nlinarith
  have hab' : fanStretch a ≤ fanStretch b := by
    simp only [fanStretch]
    have hn : 2 * a.re / ‖a‖ = 2 * b.re / ‖b‖ := by
      rw [ea, norm_smul, Real.norm_of_nonneg hτ.le, show (τ • b).re = τ * b.re by simp,
        mul_left_comm, mul_div_mul_left _ _ hτ.ne']
    rw [hn]
    have := monotone_fanCutoff hab
    have := one_lt_two_mul_re_div (hb.resolve_left (not_lt.2 hb'.le))
    nlinarith
  have : τ = 1 := le_antisymm hτ1 (by
    rw [one_le_div (by linarith)]
    exact hab')
  rw [ea, this, one_smul]

/-- The strip spread over the plane: linear on the left, polar on the right. -/
private def fanSpread (z : ℂ) : ℂ := fanPush (fanShear z)

private theorem contDiffOn_fanSpread : ContDiffOn ℝ ∞ fanSpread fanStrip := fun z _ =>
  ((contDiffAt_fanStretch.smul contDiffAt_id).comp z
    contDiff_fanShear.contDiffAt).contDiffWithinAt

private theorem bijective_fderiv_fanSpread {z : ℂ} (hz : z ∈ fanStrip) :
    Bijective (fderiv ℝ fanSpread z) := by
  have hS : DifferentiableAt ℝ fanPush (fanShear z) :=
    (contDiffAt_fanStretch.smul contDiffAt_id).differentiableAt (by simp)
  rw [show fanSpread = fanPush ∘ fanShear from rfl,
    fderiv_comp z hS (contDiff_fanShear.differentiable (by simp) z)]
  exact (bijective_fderiv_fanPush (fanShear_mem hz)).comp (bijective_fderiv_fanShear z)

private theorem injOn_fanSpread : InjOn fanSpread fanStrip := fun _ hz _ hw h =>
  injective_fanShear (injOn_fanPush (fanShear_mem hz) (fanShear_mem hw) h)

private theorem fanSpread_of_le {z : ℂ} (h : z.re ≤ 1 / 4) :
    fanSpread z = z.re + (z.im / 20 : ℝ) * I := by
  have h' : fanRate z.re = 1 := by simp [fanRate, fanCutoff_of_le h]
  simp [fanSpread, fanPush, fanStretch, fanCutoff_of_le h, fanShear, h']

private theorem fanSpread_of_half_le {z : ℂ} (h : 1 / 2 ≤ z.re) :
    fanSpread z = (2 * z.re : ℝ) * exp (Real.arctan (z.im / 20) * I) := by
  have h0 : (0 : ℝ) < z.re := by linarith
  set x := z.im / 20
  have hs : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hj : fanShear z = (z.re : ℂ) * (1 + x * I) := by
    simp [fanShear, fanRate, fanCutoff_of_half_le h, x]
    ring
  have hn : ‖(1 : ℂ) + x * I‖ = Real.sqrt (1 + x ^ 2) := by
    rw [← ofReal_one, norm_add_mul_I, one_pow]
  have he : exp (Real.arctan x * I) = ((Real.sqrt (1 + x ^ 2))⁻¹ : ℝ) * (1 + x * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast
    field_simp
  rw [fanSpread, fanPush, fanStretch, fanShear_re, fanCutoff_of_half_le h, hj, he, norm_mul,
    norm_real, Real.norm_of_nonneg h0.le, hn, real_smul]
  have hz0 : (z.re : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have hs0 : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  push_cast
  field_simp
  ring

private theorem fanSpread_re_sign {z : ℂ} (hz : z ∈ fanStrip) :
    ((fanSpread z).re < 0 ↔ z.re < 0) ∧ (1 / 4 ≤ z.re → z.re ≤ ‖fanSpread z‖) ∧
      ‖fanSpread z‖ ≤ 5 * ‖z‖ + 1 := by
  obtain ⟨h1, h2, -⟩ := fanStretch_bounds (fanShear_mem hz)
  obtain ⟨r0, -, r1⟩ := fanRate_bounds z.re
  have hre : (fanSpread z).re = fanStretch (fanShear z) * z.re := by
    simp [fanSpread, fanPush, fanShear_re]
  have hn : ‖fanSpread z‖ = fanStretch (fanShear z) * ‖fanShear z‖ := by
    rw [fanSpread, fanPush, norm_smul, Real.norm_of_nonneg (by linarith)]
  refine ⟨by rw [hre]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩, fun h => ?_, ?_⟩
  · have := (le_abs_self _).trans (abs_re_le_norm (fanSpread z))
    rw [hre] at this
    nlinarith
  · rw [fanShear_re, mul_comm, ← hn] at h2
    have h3 := norm_le_abs_re_add_abs_im (fanShear z)
    rw [fanShear_re, fanShear_im, abs_mul, abs_of_pos r0, abs_div] at h3
    norm_num at h3
    nlinarith [abs_re_le_norm z, show |z.im| < 4 from hz, abs_nonneg z.im, norm_nonneg z]

variable {k : ℝ}

/-- The step at which the radius and the squeeze take over. -/
private def fanStep (r : ℝ) : ℝ := Real.smoothTransition (160 * r - 1)

private theorem fanStep_of_le {r : ℝ} (h : r ≤ 1 / 160) : fanStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem fanStep_of_ge {r : ℝ} (h : 1 / 80 ≤ r) : fanStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_fanStep : ContDiff ℝ ∞ fanStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The radius of a fan. -/
private def fanRadius (k r : ℝ) : ℝ :=
  40 * r + fanStep r * (1 + k * (r - 1 / 40) - 40 * r)

private theorem fanRadius_spec (hk0 : 0 < k) (hk : k ≤ 1) :
    ContDiff ℝ ∞ (fanRadius k) ∧ StrictMono (fanRadius k) ∧ (∀ r, 0 < deriv (fanRadius k) r) ∧
      (∀ r ≤ 1 / 160, fanRadius k r = 40 * r) ∧ fanRadius k (1 / 40) = 1 ∧
      (∀ r, 1 / 80 ≤ r → fanRadius k r = 1 + k * (r - 1 / 40)) ∧
      ∀ r, 0 < r → 0 < fanRadius k r := by
  have hlin : ∀ r : ℝ, HasDerivAt (fun r => 1 + k * (r - 1 / 40) - 40 * r) (k - 40) r :=
    fun r => (((((hasDerivAt_id r).sub_const (1 / 40)).const_mul k).const_add 1).fun_sub
      ((hasDerivAt_id r).const_mul 40)).congr_deriv (by ring)
  have hd : ∀ r, HasDerivAt (fanRadius k) (40 + (deriv fanStep r *
      (1 + k * (r - 1 / 40) - 40 * r) + fanStep r * (k - 40))) r := fun r => by
    rw [show fanRadius k = fun r => 40 * r + fanStep r * (1 + k * (r - 1 / 40) - 40 * r) from rfl]
    simpa using ((hasDerivAt_id r).const_mul (40 : ℝ)).fun_add
      (((contDiff_fanStep.differentiable (by simp) r).hasDerivAt).fun_mul (hlin r))
  have hmono : Monotone fanStep :=
    Real.smoothTransition.monotone.comp fun a b h => by linarith
  have hpos : ∀ r, 0 < deriv (fanRadius k) r := fun r => by
    rw [(hd r).deriv]
    have h0 : 0 ≤ deriv fanStep r * (1 + k * (r - 1 / 40) - 40 * r) := by
      rcases le_or_gt r (1 / 40) with h | h
      · exact mul_nonneg hmono.deriv_nonneg (by nlinarith)
      · have h' : fanStep =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h] with x hx
          exact fanStep_of_ge (by linarith [show (1 / 40 : ℝ) < x from hx])
        simp [h'.deriv_eq]
    have h2 : fanStep r ≤ 1 := Real.smoothTransition.le_one _
    have h3 : 0 ≤ fanStep r := Real.smoothTransition.nonneg _
    rcases h3.lt_or_eq with h4 | h4
    · nlinarith [mul_pos h4 hk0]
    · rw [← h4]; linarith
  refine ⟨?_, strictMono_of_deriv_pos hpos, hpos,
    fun r hr => by simp [fanRadius, fanStep_of_le hr], ?_,
    fun r hr => by simp [fanRadius, fanStep_of_ge hr], fun r hr => ?_⟩
  · exact (contDiff_const.mul contDiff_id).add (contDiff_fanStep.mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
        (contDiff_const.mul contDiff_id)))
  · norm_num [fanRadius, fanStep_of_ge]
  · have := strictMono_of_deriv_pos hpos hr
    simpa [fanRadius, fanStep_of_le (show (0 : ℝ) ≤ 1 / 160 by norm_num)] using this

private theorem contDiff_rescaleRadius_fanRadius (hk0 : 0 < k) (hk : k ≤ 1) :
    ContDiff ℝ ∞ (rescaleRadius (fanRadius k)) ∧ Injective (rescaleRadius (fanRadius k)) ∧
      ∀ w, Bijective (fderiv ℝ (rescaleRadius (fanRadius k)) w) := by
  obtain ⟨hc, hmono, hd, hnear, -, -, hpos⟩ := fanRadius_spec hk0 hk
  have h0 : rescaleRadius (fanRadius k) =ᶠ[𝓝 0] fun w => (40 : ℝ) • w := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 160 by norm_num)]
      with w hw
    rw [rescaleRadius, hnear _ (by simpa using hw)]
    rcases eq_or_ne w 0 with rfl | h
    · simp
    · rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 h), mul_one]
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, fun v w h => ?_, fun w => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · exact (contDiffAt_id.const_smul (40 : ℝ)).congr_of_eventuallyEq h0
    · exact contDiffAt_rescaleRadius hc hw
  · have key : ∀ u : ℂ, rescaleRadius (fanRadius k) u = 0 → u = 0 := fun u hu => by
      by_contra hu0
      have := norm_rescaleRadius hu0 (hpos _ (norm_pos_iff.2 hu0)).le
      rw [hu, norm_zero] at this
      exact (hpos _ (norm_pos_iff.2 hu0)).ne this
    rcases eq_or_ne v 0 with rfl | hv
    · exact (key w (by rw [← h]; simp [rescaleRadius])).symm
    rcases eq_or_ne w 0 with rfl | hw
    · exact key v (by rw [h]; simp [rescaleRadius])
    exact injOn_rescaleRadius hmono hpos hv hw h
  · refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    rcases eq_or_ne w 0 with rfl | hw
    · rw [h0.fderiv_eq, show (fun w : ℂ => (40 : ℝ) • w) = ⇑((40 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
        from rfl, ContinuousLinearMap.fderiv] at hv
      simpa using hv
    · by_contra hv0
      have := inner_fderiv_rescaleRadius_pos (hc.differentiable (by simp) _)
        (hpos _ (norm_pos_iff.2 hw)) (hd _) hw hv0
      simp [hv] at this

/-- The point that the squeeze of a fan draws away from. -/
private def fanPole : ℂ := ⟨-3 / 5, 4 / 5⟩

private theorem norm_fanPole : ‖fanPole‖ = 1 := by
  rw [Complex.norm_def, normSq_apply]; norm_num [fanPole]

private theorem half_le_norm_sub_fanPole {u : ℂ} (h : 0 ≤ u.re ∨ u.im ≤ 0) :
    1 / 2 ≤ ‖u - fanPole‖ := by
  rcases h with h | h
  · refine le_trans ?_ (abs_re_le_norm _)
    rw [sub_re]; exact le_trans (by norm_num [fanPole]; linarith) (le_abs_self _)
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im]; exact le_trans (by norm_num [fanPole]; linarith) (neg_le_abs _)

/-- A real curve on the circle moves forwards under a squeeze. -/
private theorem hasDerivAt_arg_squeeze {s : ℝ} (hs : |s| < 1) {η c : ℂ} (hη : ‖η‖ = 1)
    (hc : ‖c‖ = 1) {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t)
    (hslit : c * ((exp (θ t * I) - s * η) / (1 - conj ((s : ℂ) * η) * exp (θ t * I))) ∈ slitPlane) :
    HasDerivAt (fun t => (c * ((exp (θ t * I) - s * η) /
      (1 - conj ((s : ℂ) * η) * exp (θ t * I)))).arg)
      (θ' * (1 - s ^ 2) / normSq (exp (θ t * I) - s * η)) t := by
  set u := exp (θ t * I) with hu
  have hun : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  set a : ℂ := s * η
  have han : ‖a‖ < 1 := by simpa [a, hη] using hs
  have hd : (1 : ℂ) - conj a * u ≠ 0 := fun h => by
    have := congrArg (‖·‖) (sub_eq_zero.1 h)
    simp [hun] at this
    linarith
  have hn : u - a ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hun; linarith
  have h1 : HasDerivAt (fun t => exp (θ t * I)) (u * (θ' * I)) t := by
    simpa using (hθ.ofReal_comp.mul_const I).cexp
  have h2 : HasDerivAt
      (fun t => c * ((exp (θ t * I) - a) / (1 - conj a * exp (θ t * I))))
      (c * ((u * (θ' * I) * (1 - conj a * u) - (u - a) * -(conj a * (u * (θ' * I)))) /
        (1 - conj a * u) ^ 2)) t := by
    exact ((h1.sub_const a).fun_div ((h1.const_mul (conj a)).const_sub 1) hd).const_mul c
  have h3 := imCLM.hasFDerivAt.comp_hasDerivAt t (h2.clog_real hslit)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [log_im, a])
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have huu : conj u * u = 1 := by rw [conj_mul', hun]; simp
  have haa : conj a * a = ((s ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; norm_cast; simp [a, hη, sq_abs]
  have e : c * ((u * (θ' * I) * (1 - conj a * u) - (u - a) * -(conj a * (u * (θ' * I)))) /
      (1 - conj a * u) ^ 2) / (c * ((u - a) / (1 - conj a * u))) =
      ((θ' * (1 - s ^ 2) / normSq (u - a) : ℝ) : ℂ) * I := by
    have e1 : u * (θ' * I) * (1 - conj a * u) - (u - a) * -(conj a * (u * (θ' * I))) =
        u * (θ' * I) * (1 - ((s ^ 2 : ℝ) : ℂ)) := by
      linear_combination -(u * (θ' * I)) * haa
    have e2 : 1 - conj a * u = u * conj (u - a) := by
      rw [map_sub]
      linear_combination -huu
    have hu0 : u ≠ 0 := fun h => by simp [h] at hun
    have hn' : conj (u - a) ≠ 0 := (map_ne_zero _).2 hn
    push_cast at e1 ⊢
    rw [e1, e2, ← mul_conj (u - a)]
    field_simp
  rw [imCLM_apply, e, im_ofReal_mul, I_im, mul_one]

/-- For finitely many units, one of them `v`, there are an ellipse, rays in the upper left
quadrant, one for each unit, and a small increasing angle, such that for every small rate `k`
some injective immersion of the strip `|im z| < 4` takes the ellipse to the disc and the rays to
the directions of the units, is `(1 + k (re z - r₀)) exp (ψ (im z) I) v` right of `re z = 1/2`,
and grows at most linearly with rate `k`. -/
theorem exists_wrappedStrip {M : Finset ℂ} (hM : ∀ w ∈ M, ‖w‖ = 1) {v : ℂ} (hv : v ∈ M) {s₀ : ℝ}
    (hs₀ : 0 < s₀) :
    ∃ (A : ℂ ≃L[ℝ] ℂ) (m : ℂ → ℝ) (r₀ : ℝ) (ψ : ℝ → ℝ),
      (∀ z, ‖A z‖ ≤ 1 → |z.re| < 1 / 4 ∧ |z.im| < 1) ∧ (∀ w ∈ M, 0 < m w) ∧ InjOn m M ∧
      0 < r₀ ∧ r₀ < 1 / 4 ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Ioo 0 s₀) ∧ (∀ t, 0 < deriv ψ t) ∧
      ∀ k ∈ Ioc (0 : ℝ) 1, ∃ p : ℂ → ℂ, ContDiffOn ℝ ∞ p {z | |z.im| < 4} ∧
        InjOn p {z | |z.im| < 4} ∧ (∀ z, |z.im| < 4 → Bijective (fderiv ℝ p z)) ∧
        (∀ z, |z.im| < 4 → (‖p z‖ ≤ 1 ↔ ‖A z‖ ≤ 1) ∧ (‖p z‖ = 1 ↔ ‖A z‖ = 1)) ∧
        closedBall 0 1 ⊆ p '' {z | |z.im| < 4} ∧
        (∀ z, |z.im| < 4 → ‖p z‖ ≤ 1 + k * (5 * ‖z‖ + 1)) ∧
        (∀ z, |z.im| < 4 → 1 ≤ ‖p z‖ → ∀ w ∈ M,
          (p z / (‖p z‖ : ℂ) = w ↔ 0 < z.im ∧ z.re = -m w * z.im)) ∧
        ∀ z, |z.im| < 4 → 1 / 2 ≤ z.re →
          p z = (1 + k * (z.re - r₀) : ℝ) * exp (ψ z.im * I) * v := by
  -- the direction near which everything on the right goes
  obtain ⟨δ, hδ, hδM⟩ : ∃ δ ∈ Ioo (0 : ℝ) (min s₀ 1), ∀ w ∈ M, v * exp (δ * I) ≠ w := by
    have hinj : InjOn (fun x : ℝ => v * exp (x * I)) (Ioo (0 : ℝ) (min s₀ 1)) := by
      intro x hx y hy h
      have hv0 : v ≠ 0 := fun e => by simpa [e] using hM v hv
      have := congrArg arg (mul_left_cancel₀ hv0 h)
      have hπ := Real.two_le_pi
      rw [arg_exp_mul_I, arg_exp_mul_I, toIocMod_eq_self _ |>.2, toIocMod_eq_self _ |>.2] at this
      · exact this
      all_goals constructor <;> linarith [hx.1, hy.1, hx.2, hy.2, min_le_right s₀ (1 : ℝ)]
    obtain ⟨x, hx, hxM⟩ := (((Ioo_infinite (lt_min hs₀ one_pos)).image hinj).exists_notMem_finset M)
    obtain ⟨δ, hδ, rfl⟩ := hx
    exact ⟨δ, hδ, fun w hw h => hxM (by simpa [h] using hw)⟩
  obtain ⟨σ, hω, hωarg⟩ : ∃ σ > 0, ∀ z : ℂ, ‖z - 1‖ < σ →
      z ∈ slitPlane ∧ |z.arg| < min δ (s₀ - δ) := by
    have hpos : 0 < min δ (s₀ - δ) := lt_min hδ.1 (by linarith [hδ.2, min_le_left s₀ (1 : ℝ)])
    have h1 : ∀ᶠ z : ℂ in 𝓝 1, z ∈ slitPlane ∧ |z.arg| < min δ (s₀ - δ) :=
      (isOpen_slitPlane.eventually_mem one_mem_slitPlane).and
        (((continuousAt_arg one_mem_slitPlane).abs).eventually_lt_const (by simpa using hpos))
    obtain ⟨σ, hω, hball⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨σ, hω, fun z hz => hball (by rwa [dist_eq_norm])⟩
  obtain ⟨e, he, heM⟩ : ∃ e > 0, ∀ w ∈ M, e ≤ ‖v * exp (δ * I) - w‖ := by
    refine ⟨M.inf' ⟨v, hv⟩ fun w => ‖v * exp (δ * I) - w‖, ?_, fun w hw => Finset.inf'_le _ hw⟩
    exact (Finset.lt_inf'_iff _).2 fun w hw => norm_pos_iff.2 (sub_ne_zero.2 (hδM w hw))
  set ε := min (min σ e / 16) (1 / 8)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  set s := 1 - ε with hsdef
  have hs : |s| < 1 := abs_lt.2 ⟨by linarith [min_le_right (min σ e / 16) (1 / 8 : ℝ)], by linarith⟩
  set α : ℝ → ℂ := fun r => (fanStep r * s : ℝ) * fanPole
  have hα : ∀ r, ‖α r‖ < 1 := fun r => by
    rw [norm_mul, norm_fanPole, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) hs
    rw [abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg (160 * r - 1), show fanStep r =
      Real.smoothTransition (160 * r - 1) from rfl], Real.smoothTransition.le_one _⟩
  have hαc : ContDiff ℝ ∞ α :=
    (ofRealCLM.contDiff.comp (contDiff_fanStep.mul contDiff_const)).mul contDiff_const
  have hα0 : ∀ r ≤ 1 / 160, α r = 0 := fun r hr => by simp [α, fanStep_of_le hr]
  have hα1 : ∀ r, 1 / 80 ≤ r → α r = s * fanPole := fun r hr => by simp [α, fanStep_of_ge hr]
  set c₀ : ℂ := v * exp (δ * I) * -conj fanPole
  have hc₀ : ‖c₀‖ = 1 := by simp [c₀, hM v hv, norm_fanPole, norm_exp_ofReal_mul_I]
  have hpole : -conj fanPole * -fanPole = 1 := by
    rw [neg_mul_neg, conj_mul', norm_fanPole]; simp
  -- all directions but those of the upper left quadrant go near `v * exp (δ * I)`
  have hclose : ∀ u : ℂ, ‖u‖ = 1 → (0 ≤ u.re ∨ u.im ≤ 0) →
      ‖-conj fanPole * circleSqueeze α u - 1‖ < min σ e := fun u hu hside => by
    have h := norm_circleSqueeze_add_le hα norm_fanPole (s := s) (c := 1 / 4) (w := u)
      (by linarith) (by linarith [min_le_right (min σ e / 16) (1 / 8 : ℝ)])
      (fun h => by simp [h] at hu) (by rw [hu]; exact hα1 1 (by norm_num))
      (by simp only [hu, ofReal_one, mul_one]; linarith [half_le_norm_sub_fanPole hside])
    rw [hu] at h
    simp only [ofReal_one, mul_one] at h
    have e' : -conj fanPole * circleSqueeze α u - 1 =
        -conj fanPole * (circleSqueeze α u + fanPole) := by
      rw [mul_add, ← hpole]; ring
    rw [e', norm_mul, norm_neg, norm_conj, norm_fanPole, one_mul]
    linarith [min_le_left (min σ e / 16) (1 / 8 : ℝ)]
  -- the ray of a unit
  set pre : ℂ → ℂ := fun w => circleSqueeze (-α) (w / c₀)
  have hc₀0 : c₀ ≠ 0 := fun h => by simp [h] at hc₀
  have hpre : ∀ w ∈ M, ‖pre w‖ = 1 ∧ c₀ * circleSqueeze α (pre w) = w ∧
      (pre w).re < 0 ∧ 0 < (pre w).im := fun w hw => by
    have h1 : ‖pre w‖ = 1 := by
      simp only [pre]
      rw [norm_circleSqueeze (fun r => by simpa using hα r), norm_div, hM w hw, hc₀, div_one]
    have h2 : c₀ * circleSqueeze α (pre w) = w := by
      have h' := circleSqueeze_neg_circleSqueeze (α := -α) (fun r => by simpa using hα r) (w / c₀)
      rw [neg_neg] at h'
      rw [h', mul_div_cancel₀ _ hc₀0]
    by_contra hq
    simp only [h1, h2, true_and, not_and_or, not_lt] at hq
    have h3 := hclose _ h1 hq
    refine (lt_of_lt_of_le h3 ((min_le_right _ _).trans (heM w hw))).ne ?_
    rw [← norm_neg, neg_sub]
    have h4 : ‖v * exp (δ * I)‖ = 1 := by simp [hM v hv, norm_exp_ofReal_mul_I]
    calc ‖1 - -conj fanPole * circleSqueeze α (pre w)‖
        = ‖v * exp (δ * I) * (1 - -conj fanPole * circleSqueeze α (pre w))‖ := by
          rw [norm_mul, h4, one_mul]
      _ = ‖v * exp (δ * I) - w‖ := by
          conv_rhs => arg 1; arg 2; rw [← h2]
          simp only [c₀]
          ring_nf
  set m : ℂ → ℝ := fun w => -((pre w).re / (20 * (pre w).im))
  have hmpos : ∀ w ∈ M, 0 < m w := fun w hw =>
    neg_pos.2 (div_neg_of_neg_of_pos (hpre w hw).2.2.1 (by linarith [(hpre w hw).2.2.2]))
  -- the angle on the right
  set g : ℝ → ℂ := fun t => -conj fanPole * circleSqueeze α (exp (Real.arctan (t / 20) * I))
  have hg : ∀ t, g t ∈ slitPlane ∧ |(g t).arg| < min δ (s₀ - δ) ∧ ‖g t‖ = 1 := fun t => by
    have hu : ‖exp (Real.arctan (t / 20) * I)‖ = 1 := norm_exp_ofReal_mul_I _
    have h := hclose _ hu (Or.inl (by
      rw [exp_ofReal_mul_I_re]; exact (Real.cos_arctan_pos _).le))
    exact ⟨(hωarg _ (h.trans_le (min_le_left _ _))).1, (hωarg _ (h.trans_le (min_le_left _ _))).2,
      by simp [g, norm_circleSqueeze hα, norm_fanPole, hu]⟩
  set ψ : ℝ → ℝ := fun t => δ + (g t).arg
  have hψc : ContDiff ℝ ∞ ψ := by
    refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun t => ?_)
    have h : (fun t => (g t).arg) = fun t => (log (g t)).im := funext fun t => (log_im _).symm
    rw [h]
    have hg' : ContDiff ℝ ∞ g := contDiff_const.mul ((contDiff_circleSqueeze hα hαc
      (show (0 : ℝ) < 1 / 160 by norm_num) hα0).comp
      ((ofRealCLM.contDiff.comp (Real.contDiff_arctan.comp (contDiff_id.div_const 20))).mul
        contDiff_const).cexp)
    exact imCLM.contDiff.contDiffAt.comp t
      (((contDiffAt_log (hg t).1).restrict_scalars ℝ).comp t hg'.contDiffAt)
  have hψd : ∀ t, 0 < deriv ψ t := fun t => by
    have hfun : ψ = fun t => δ + (-conj fanPole * ((exp (Real.arctan (t / 20) * I) -
        (s : ℂ) * fanPole) / (1 - conj ((s : ℂ) * fanPole) *
          exp (Real.arctan (t / 20) * I)))).arg := by
      funext t
      simp [ψ, g, circleSqueeze, norm_exp_ofReal_mul_I, hα1 1 (by norm_num)]
    have hθ : HasDerivAt (fun t => Real.arctan (t / 20)) (1 / (1 + (t / 20) ^ 2) * (1 / 20)) t :=
      ((hasDerivAt_id t).div_const 20).arctan
    have h := (hasDerivAt_arg_squeeze hs norm_fanPole (c := -conj fanPole)
      (by simp [norm_fanPole]) hθ (by
        have := (hg t).1
        simpa [g, circleSqueeze, norm_exp_ofReal_mul_I, hα1 1 (by norm_num)] using
          this)).const_add δ
    rw [hfun, h.deriv]
    have h0 : exp (Real.arctan (t / 20) * I) - (s : ℂ) * fanPole ≠ 0 := fun e => by
      have := congrArg (‖·‖) (sub_eq_zero.1 e)
      simp [norm_exp_ofReal_mul_I, norm_fanPole] at this
      linarith
    have h1 := normSq_pos.2 h0
    have h2 : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    positivity
  -- the ellipse
  let A : ℂ ≃L[ℝ] ℂ := equivRealProdCLM.trans
    (((ContinuousLinearEquiv.smulLeft (Units.mk0 (40 : ℝ) (by norm_num))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) (by norm_num)))).trans
      equivRealProdCLM.symm)
  have hA : ∀ z, A z = (40 : ℝ) • ((z.re : ℂ) + (z.im / 20 : ℝ) * I) := fun z => by
    have h : A z = ((40 * z.re : ℝ) : ℂ) + ((2 * z.im : ℝ) : ℂ) * I := by
      simp [A, Units.smul_def, equivRealProdCLM_symm_apply]
    rw [h, real_smul]
    push_cast
    ring
  refine ⟨A, m, 1 / 80, ψ, fun z hz => ?_, hmpos, fun a ha b hb h => ?_, by norm_num, by norm_num,
    hψc, fun t => ?_, hψd, fun k hk => ?_⟩
  · have h1 := (abs_re_le_norm (A z)).trans hz
    have h2 := (abs_im_le_norm (A z)).trans hz
    simp [hA, abs_mul] at h1 h2
    rw [abs_div] at h2
    norm_num at h2
    constructor <;> linarith
  · obtain ⟨na, ea, a1, a2⟩ := hpre a ha
    obtain ⟨nb, eb, b1, b2⟩ := hpre b hb
    have : pre a = pre b := by
      simp only [m, neg_inj] at h
      rw [div_eq_div_iff (by linarith) (by linarith)] at h
      have hs' : (pre a).re ^ 2 + (pre a).im ^ 2 = 1 ∧ (pre b).re ^ 2 + (pre b).im ^ 2 = 1 := by
        constructor <;> rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq] <;> simp [na, nb]
      have hre : (pre a).im ^ 2 = (pre b).im ^ 2 := by
        have h' : ((pre a).re * (pre b).im) ^ 2 = ((pre b).re * (pre a).im) ^ 2 := by
          rw [show (pre a).re * (pre b).im = (pre b).re * (pre a).im by linarith]
        nlinarith
      have him := (sq_eq_sq₀ a2.le b2.le).1 hre
      refine Complex.ext ?_ him
      rw [him] at h
      exact mul_right_cancel₀ (by linarith : (20 * (pre b).im) ≠ 0) h
    rw [← ea, ← eb, this]
  · have h := (hg t).2.1
    rw [lt_min_iff, abs_lt, abs_lt] at h
    exact ⟨by simp only [ψ]; linarith [h.1.1], by simp only [ψ]; linarith [h.2.2]⟩
  obtain ⟨hρc, hρm, -, hρ0, hρ1, hρlin, hρpos⟩ := fanRadius_spec (k := k / 2) (by linarith [hk.1])
    (by linarith [hk.2, hk.1])
  obtain ⟨hRc, hRi, hRd⟩ := contDiff_rescaleRadius_fanRadius (k := k / 2) (by linarith [hk.1])
    (by linarith [hk.2, hk.1])
  set R := rescaleRadius (fanRadius (k / 2))
  set p : ℂ → ℂ := fun z => c₀ * R (circleSqueeze α (fanSpread z))
  have hSq := contDiff_circleSqueeze hα hαc (show (0 : ℝ) < 1 / 160 by norm_num) hα0
  have hnorm : ∀ z, ‖p z‖ = fanRadius (k / 2) ‖fanSpread z‖ := fun z => by
    simp only [p, R, norm_mul, hc₀, one_mul]
    rcases eq_or_ne (fanSpread z) 0 with h | h
    · simp [h, rescaleRadius, hρ0 0 (by norm_num)]
    · rw [norm_rescaleRadius, norm_circleSqueeze hα]
      · intro e
        exact h ((injective_circleSqueeze hα) (e.trans circleSqueeze_zero.symm))
      · rw [norm_circleSqueeze hα]; exact (hρpos _ (norm_pos_iff.2 h)).le
  have hcore : ∀ z ∈ fanStrip, (‖fanSpread z‖ ≤ 1 / 40 ↔ ‖A z‖ ≤ 1) ∧
      (‖fanSpread z‖ = 1 / 40 ↔ ‖A z‖ = 1) := fun z hz => by
    rcases le_or_gt z.re (1 / 4) with h | h
    · rw [fanSpread_of_le h, hA, norm_smul]
      norm_num
      constructor <;> constructor <;> intro h' <;> linarith
    · have h1 := (fanSpread_re_sign hz).2.1 h.le
      have h2 : 10 ≤ ‖A z‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm (A z)))
        rw [hA, smul_re, add_re, ofReal_re, re_ofReal_mul, I_re, smul_eq_mul]
        linarith
      constructor <;> constructor <;> intro h' <;> linarith
  have hdir : ∀ z, 1 / 80 ≤ ‖fanSpread z‖ → p z = (‖p z‖ : ℝ) *
      (c₀ * circleSqueeze α ((‖fanSpread z‖ : ℂ)⁻¹ * fanSpread z)) := fun z hz => by
    have h0 : fanSpread z ≠ 0 := fun h => by norm_num [h] at hz
    rw [hnorm]
    simp only [p, R, rescaleRadius, norm_circleSqueeze hα, real_smul]
    set q := fanSpread z
    have hq : (‖q‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    set u := (‖q‖ : ℂ)⁻¹ * q with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_mul, norm_inv, norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hqu : q = (‖q‖ : ℂ) * u := by rw [hudef, mul_inv_cancel_left₀ hq]
    have hom : circleSqueeze α q = (‖q‖ : ℂ) * circleSqueeze α u := by
      rw [circleSqueeze, circleSqueeze, hu, hα1 _ hz, hα1 1 (by norm_num), ofReal_one, one_mul,
        mul_one]
      congr 1
      rw [show q - (s : ℂ) * fanPole * ‖q‖ = ‖q‖ * (u - (s : ℂ) * fanPole) by
          rw [mul_sub, ← hqu]; ring,
        show (‖q‖ : ℂ) - conj ((s : ℂ) * fanPole) * q =
            ‖q‖ * (1 - conj ((s : ℂ) * fanPole) * u) by rw [mul_sub, mul_left_comm, ← hqu]; ring,
        mul_div_mul_left _ _ hq]
    rw [hom, ofReal_div, ← mul_assoc ((_ : ℂ) / _), div_mul_cancel₀ _ hq]
    ring
  refine ⟨p, ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun Z hZ => ?_, fun z hz => ?_,
    fun z hz h1 w hw => ?_, fun z hz h => ?_⟩
  · exact contDiffOn_const.mul ((hRc.comp hSq).comp_contDiffOn contDiffOn_fanSpread)
  · exact fun z hz w hw h => injOn_fanSpread hz hw
      (injective_circleSqueeze hα (hRi (mul_left_cancel₀ hc₀0 h)))
  · have hd1 : DifferentiableAt ℝ fanSpread z :=
      (contDiffOn_fanSpread.contDiffAt (isOpen_fanStrip.mem_nhds hz)).differentiableAt (by simp)
    have hd2 := hSq.differentiable (by simp) (fanSpread z)
    have hd3 := hRc.differentiable (by simp) (circleSqueeze α (fanSpread z))
    have hf : HasFDerivAt p _ z :=
      ((hd3.hasFDerivAt.comp z (hd2.hasFDerivAt.comp z hd1.hasFDerivAt)).const_mul c₀)
    rw [hf.fderiv]
    refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_eq_zero, hc₀0,
      false_or] at hu
    exact (injective_iff_map_eq_zero _).1 (bijective_fderiv_fanSpread hz).1 u
      ((injective_iff_map_eq_zero _).1
        (bijective_fderiv_circleSqueeze hα hαc (show (0 : ℝ) < 1 / 160 by norm_num) hα0 _).1 _
        ((injective_iff_map_eq_zero _).1 (hRd _).1 _ hu))
  · rw [hnorm]
    have e1 := hρm.le_iff_le (a := ‖fanSpread z‖) (b := 1 / 40)
    have e2 := hρm.injective.eq_iff (a := ‖fanSpread z‖) (b := 1 / 40)
    rw [hρ1] at e1 e2
    exact ⟨e1.trans (hcore z hz).1, e2.trans (hcore z hz).2⟩
  · rw [mem_closedBall_zero_iff] at hZ
    obtain ⟨w, hw⟩ : ∃ w, c₀ * R (circleSqueeze α w) = Z ∧ ‖w‖ ≤ 1 / 40 := by
      rcases eq_or_ne Z 0 with rfl | hZ0
      · exact ⟨0, by simp [R, rescaleRadius]⟩
      obtain ⟨r, hr, hrZ⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 40 by norm_num)
        hρc.continuous.continuousOn
        (show ‖Z‖ ∈ Icc (fanRadius (k / 2) 0) (fanRadius (k / 2) (1 / 40))
          by rw [hρ0 0 (by norm_num), hρ1]; exact ⟨by simp, hZ⟩)
      have hr0 : 0 < r := hr.1.lt_of_ne fun h => hZ0 (norm_eq_zero.1 (by
        rw [← hrZ, ← h, hρ0 0 (by norm_num), mul_zero]))
      obtain ⟨w, hw⟩ := surjective_circleSqueeze hα ((r / ‖Z‖ : ℝ) * (Z / c₀))
      have hn : ‖((r / ‖Z‖ : ℝ) : ℂ) * (Z / c₀)‖ = r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hr0.le (norm_nonneg _)), norm_div,
          hc₀, div_one, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hZ0)]
      refine ⟨w, ?_, by rw [← norm_circleSqueeze hα w, hw, hn]; exact hr.2⟩
      simp only [R, hw, rescaleRadius, hn, hrZ, real_smul]
      have hZn : (‖Z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hZ0)
      have hrn : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
      push_cast
      field_simp
    have h1 := (abs_re_le_norm w).trans hw.2
    have h2 := (abs_im_le_norm w).trans hw.2
    rw [abs_le] at h1 h2
    refine ⟨⟨w.re, 20 * w.im⟩, show |20 * w.im| < 4 by rw [abs_lt]; constructor <;> linarith, ?_⟩
    rw [← hw.1]
    simp only [p]
    congr 3
    rw [fanSpread_of_le (show (⟨w.re, 20 * w.im⟩ : ℂ).re ≤ 1 / 4 by dsimp; linarith)]
    apply Complex.ext <;> simp
  · rw [hnorm]
    refine (hρm.monotone ((fanSpread_re_sign hz).2.2.trans (le_max_left _ (1 / 80)))).trans ?_
    rw [hρlin _ (le_max_right _ _)]
    have hz0 := norm_nonneg z
    have : max (5 * ‖z‖ + 1) (1 / 80) = 5 * ‖z‖ + 1 := max_eq_left (by linarith)
    rw [this]
    nlinarith [hk.1, hk.2]
  · obtain ⟨nw, ew, w1, w2⟩ := hpre w hw
    have hq : 1 / 40 ≤ ‖fanSpread z‖ := by
      rw [hnorm, ← hρ1, hρm.le_iff_le] at h1; exact h1
    have hq0 : (‖fanSpread z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have hd := hdir z (by linarith)
    have hp0 : (‖p z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    have hdiv : p z / (‖p z‖ : ℂ) =
        c₀ * circleSqueeze α ((‖fanSpread z‖ : ℂ)⁻¹ * fanSpread z) := by
      conv_lhs => arg 1; rw [hd]
      exact mul_div_cancel_left₀ _ hp0
    have key : ∀ X, c₀ * circleSqueeze α X = w ↔ X = pre w := fun X =>
      ⟨fun h => injective_circleSqueeze hα (mul_left_cancel₀ hc₀0 (h.trans ew.symm)),
        fun h => by rw [h, ew]⟩
    rw [hdiv, key, inv_mul_eq_iff_eq_mul₀ hq0]
    constructor
    · intro h
      have hlt : z.re < 0 := (fanSpread_re_sign hz).1.1 (by
        rw [h, re_ofReal_mul]; exact mul_neg_of_pos_of_neg (by linarith) w1)
      rw [fanSpread_of_le (by linarith)] at h hq
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      set N := ‖(z.re : ℂ) + ((z.im / 20 : ℝ) : ℂ) * I‖
      refine ⟨by nlinarith, ?_⟩
      simp only [m, neg_neg]
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]
      nlinarith
    · rintro ⟨him, hre⟩
      have hm := hmpos w hw
      rw [fanSpread_of_le (by nlinarith : z.re ≤ 1 / 4)]
      set τ := z.im / (20 * (pre w).im)
      have hτ : 0 < τ := div_pos him (by linarith)
      have e : (z.re : ℂ) + ((z.im / 20 : ℝ) : ℂ) * I = (τ : ℂ) * pre w := by
        apply Complex.ext
        · rw [re_ofReal_mul, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero, hre]
          simp only [m, τ]
          field_simp
        · rw [im_ofReal_mul, add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add]
          simp only [τ]
          field_simp
      rw [e, norm_mul, nw, mul_one, norm_real, Real.norm_of_nonneg hτ.le]
  · have hsp := fanSpread_of_half_le h
    have hn : ‖fanSpread z‖ = 2 * z.re := by
      rw [hsp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hd := hdir z (by rw [hn]; linarith)
    rw [hd, hnorm, hn, hρlin _ (by linarith), hsp]
    have e1 : ((2 * z.re : ℝ) : ℂ)⁻¹ * (((2 * z.re : ℝ) : ℂ) * exp (Real.arctan (z.im / 20) * I))
        = exp (Real.arctan (z.im / 20) * I) :=
      inv_mul_cancel_left₀ (ofReal_ne_zero.2 (by linarith)) _
    rw [e1, mul_assoc ((1 + k * (z.re - 1 / 80) : ℝ) : ℂ),
      show 1 + k / 2 * (2 * z.re - 1 / 40) = 1 + k * (z.re - 1 / 80) by ring]
    congr 1
    have hexp : exp (ψ z.im * I) = exp (δ * I) * g z.im := by
      conv_rhs => rw [← norm_mul_exp_arg_mul_I (g z.im), (hg z.im).2.2, ofReal_one, one_mul]
      rw [← exp_add]
      congr 1
      simp only [ψ, ofReal_add]; ring
    rw [hexp]
    simp only [c₀, g]
    ring

end Canon

end

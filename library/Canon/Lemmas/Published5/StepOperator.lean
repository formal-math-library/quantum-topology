/-
A Cauchy-Riemann operator of index one on the strip that is constant near both ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ScalarOperator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The step operator

The coefficient `step` rises from `-π/2` to `π/2` and is constant for `|t| ≥ 1`.  The operator with
the potential `i step(t)` is onto, and its kernel is spanned by the positive function
`exp (-∫ step)`: so one equation, the real part of the value at a point, frames it.

## Main results

* `Published5.StepOperator.isFraming`: the framing with one equation.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published5.StepOperator

/-- The smooth step from `-π/2` to `π/2`. -/
def step (t : ℝ) : ℝ := π / 2 * (2 * Real.smoothTransition ((t + 1) / 2) - 1)

theorem step_of_le {t : ℝ} (ht : t ≤ -1) : step t = -(π / 2) := by
  rw [step, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem step_of_ge {t : ℝ} (ht : 1 ≤ t) : step t = π / 2 := by
  rw [step, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_step : ContDiff ℝ ∞ step :=
  contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const)

theorem abs_step_le (t : ℝ) : |step t| ≤ π / 2 := by
  have h0 := Real.smoothTransition.nonneg ((t + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((t + 1) / 2)
  rw [step, abs_mul, abs_of_pos Real.pi_div_two_pos]
  exact mul_le_of_le_one_right Real.pi_div_two_pos.le (abs_le.2 ⟨by linarith, by linarith⟩)

theorem exists_bound_iteratedDeriv (i : ℕ) : ∃ C, ∀ t, |iteratedDeriv i step t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_step.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  have hconst : ∀ {c t : ℝ}, step =ᶠ[𝓝 t] (fun _ => c) → |c| = π / 2 →
      |iteratedDeriv i step t| ≤ π / 2 := fun {c t} h hc => by
    rw [h.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs
    · exact hc.le
    · simpa using Real.pi_div_two_pos.le
  refine ⟨max C (π / 2), fun t => ?_⟩
  by_cases h : t ∈ Icc (-2 : ℝ) 2
  · exact (hC t h).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rcases lt_or_ge t (-2) with h1 | h1
  · refine hconst (c := -(π / 2)) ?_ (by rw [abs_neg, abs_of_pos Real.pi_div_two_pos])
    filter_upwards [Iio_mem_nhds (show t < -1 by linarith)] with x hx using step_of_le hx.le
  · refine hconst (c := π / 2) ?_ (abs_of_pos Real.pi_div_two_pos)
    have h2 : 2 < t := lt_of_not_ge fun h2 => h ⟨h1, h2⟩
    filter_upwards [Ioi_mem_nhds (show 1 < t by linarith)] with x hx using step_of_ge hx.le

/-- The integral of the step. -/
def height (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, step x

theorem hasDerivAt_height (t : ℝ) : HasDerivAt height (step t) t :=
  (contDiff_step.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem height_zero : height 0 = 0 := intervalIntegral.integral_same

theorem height_le (t : ℝ) : height t ≤ π / 2 * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := step)
    (C := π / 2) fun x _ => abs_step_le x
  rw [sub_zero] at h
  exact (le_abs_self _).trans h

theorem le_height (t : ℝ) : π / 2 * |t| - π ≤ height t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable step volume a b := fun a b =>
    contDiff_step.continuous.intervalIntegrable a b
  have hb : ∀ t, -(π / 2 * |t|) ≤ height t := fun t => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := step)
      (C := π / 2) fun x _ => abs_step_le x
    rw [sub_zero] at h
    exact (abs_le.1 h).1
  have hp := Real.pi_pos
  rcases le_total 1 t with h1 | h1
  · have e : height t = height 1 + π / 2 * (t - 1) := by
      have h : ∫ x in (1 : ℝ)..t, step x = ∫ _ in (1 : ℝ)..t, π / 2 :=
        intervalIntegral.integral_congr fun x hx =>
          step_of_ge (by rw [uIcc_of_le h1] at hx; exact hx.1)
      rw [height, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t), h,
        intervalIntegral.integral_const, smul_eq_mul, height, mul_comm (t - 1)]
    have := hb 1
    rw [abs_one] at this
    rw [e, abs_of_nonneg (by linarith)]
    linarith
  rcases le_total t (-1) with h2 | h2
  · have e : height t = height (-1) + -(π / 2) * (t + 1) := by
      have h : ∫ x in (-1 : ℝ)..t, step x = ∫ _ in (-1 : ℝ)..t, -(π / 2) :=
        intervalIntegral.integral_congr fun x hx =>
          step_of_le (by rw [uIcc_of_ge h2] at hx; exact hx.2)
      rw [height, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (-1)) (hi (-1) t), h,
        intervalIntegral.integral_const, smul_eq_mul, height, mul_comm (t - -1), sub_neg_eq_add]
    have := hb (-1)
    rw [abs_neg, abs_one] at this
    rw [e, abs_of_nonpos (by linarith)]
    linarith
  · have := hb t
    have h3 : |t| ≤ 1 := abs_le.2 ⟨h2, h1⟩
    nlinarith

/-- The function that spans the kernel. -/
def wave (t : ℝ) : ℝ := Real.exp (-height t)

theorem wave_pos (t : ℝ) : 0 < wave t := Real.exp_pos _

theorem hasDerivAt_wave (t : ℝ) : HasDerivAt wave (-(step t * wave t)) t := by
  refine (hasDerivAt_height t).neg.exp.congr_deriv ?_
  rw [wave, Pi.neg_apply]
  ring

theorem wave_le (t : ℝ) : wave t ≤ Real.exp π * Real.exp (-(π / 2) * |t|) := by
  rw [wave, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [le_height t])

theorem le_wave (t : ℝ) : Real.exp (-(π / 2) * |t|) ≤ wave t :=
  Real.exp_le_exp.2 (by linarith [height_le t])

/-- The integral of a function of exponential growth. -/
theorem abs_integral_le {F : ℝ → ℝ} (hF : Continuous F) {K r : ℝ} (hr : 1 ≤ r)
    (hK : ∀ t, |F t| ≤ K * Real.exp (r * |t|)) (t : ℝ) :
    |∫ x in (0 : ℝ)..t, F x| ≤ K * Real.exp (r * |t|) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have key : ∀ {G : ℝ → ℝ}, Continuous G → (∀ t, |G t| ≤ K * Real.exp (r * |t|)) → ∀ t ≥ 0,
      |∫ x in (0 : ℝ)..t, G x| ≤ K * Real.exp (r * |t|) := fun {G} hG hb t ht => by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := G)
      (g := fun x => K * Real.exp (r * x)) ht (Eventually.of_forall fun x hx => by
        have := hb x
        rwa [abs_of_pos hx.1] at this) (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (by linarith : r ≠ 0), integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    exact (mul_le_of_le_one_left (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (inv_le_one_of_one_le₀ hr)).trans (sub_le_self _ zero_le_one)
  rcases le_total 0 t with ht | ht
  · exact key hF hK t ht
  · have h := key (G := fun x => F (-x)) (hF.comp continuous_neg)
      (fun x => by simpa using hK (-x)) (-t) (neg_nonneg.2 ht)
    rwa [intervalIntegral.integral_comp_neg F, neg_neg, neg_zero, intervalIntegral.integral_symm,
      abs_neg, abs_neg] at h

/-- The step as a coefficient. -/
def coefficient : Coefficient where
  toFun := step
  bound := Real.exp π
  bound_nonneg := Real.exp_nonneg _
  smooth := contDiff_step
  abs_le_pi := abs_step_le
  bounded := exists_bound_iteratedDeriv
  exists_zeroMode g K δ hg hδ hδ' hK := by
    have hw : Continuous wave := continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_wave t).continuousAt
    have hF : Continuous fun t => g t / wave t := hg.div hw fun t => (wave_pos t).ne'
    have hb := abs_integral_le hF (K := K) (r := π / 2 - δ) (by linarith [Real.pi_gt_three])
      fun t => by
        rw [abs_div, abs_of_pos (wave_pos t), div_le_iff₀ (wave_pos t)]
        have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
        refine (hK t).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_wave t) (Real.exp_nonneg _))
        rw [← Real.exp_add]
        ring_nf
    refine ⟨fun t => wave t * ∫ x in (0 : ℝ)..t, g x / wave x, fun t => ?_, fun t => ?_⟩
    · refine ((hasDerivAt_wave t).mul
        (hF.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
      have := (wave_pos t).ne'
      field_simp
      ring
    · rw [abs_mul, abs_of_pos (wave_pos t)]
      refine (mul_le_mul (wave_le t) (hb t) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show Real.exp π * Real.exp (-(π / 2) * |t|) * (K * Real.exp ((π / 2 - δ) * |t|)) =
        Real.exp π * K * (Real.exp (-(π / 2) * |t|) * Real.exp ((π / 2 - δ) * |t|)) by ring,
        ← Real.exp_add]
      ring_nf

/-- The solutions of the equation of the constant mode. -/
theorem eq_mul_wave {c : ℝ → ℝ} (hc : ∀ t, HasDerivAt c (-(step t * c t)) t) (t : ℝ) :
    c t = c 0 * wave t := by
  have hd : ∀ x, HasDerivAt (fun y => c y * Real.exp (height y)) 0 x := fun x => by
    refine ((hc x).mul (hasDerivAt_height x).exp).congr_deriv ?_
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp only [height_zero, Real.exp_zero, mul_one] at h
  rw [← h, wave, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem wave_zero : wave 0 = 1 := by rw [wave, height_zero, neg_zero, Real.exp_zero]

theorem hasFDerivAt_wave (p : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => (wave q.2 : ℂ))
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-(step p.2 • (wave p.2 : ℂ)))) p := by
  have h : HasDerivAt (fun t => (wave t : ℂ)) (-(step p.2 * wave p.2) : ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ p) := (hasDerivAt_wave p.2).ofReal_comp
  refine (h.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
  ext <;> simp

/-- The function decays with all derivatives. -/
theorem isRapid_wave : IsRapid fun p => (wave p.2 : ℂ) := by
  have hd : DifferentiableOn ℝ (fun q : ℝ × ℝ => (wave q.2 : ℂ)) HeegaardFloer.strip := fun p _ =>
    (hasFDerivAt_wave p).differentiableAt.differentiableWithinAt
  have h0 : IsDecaying 0 fun p : ℝ × ℝ => (wave p.2 : ℂ) :=
    isDecaying_zero_of_bound hd.continuousOn Real.pi_div_two_pos fun p _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (wave_pos _).le]
      exact wave_le p.2
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    refine h0.succ hd (((ih.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hasBoundedDeriv_comp_snd
      contDiff_step exists_bound_iteratedDeriv)).clm_comp (-ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ)
        ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr fun p hp => ?_)
    rw [(hasFDerivAt_wave p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hp), map_neg]
    rfl

/-- The section that spans the kernel. -/
def waveSection : ℝ × ℝ → Fin 1 → ℂ := toSection fun p => (wave p.2 : ℂ)

theorem waveSection_mem : waveSection ∈ stripSections 1 :=
  toSection_mem_stripSections isRapid_wave fun _ => ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-- One equation: the real part of the value at the origin. -/
def valueBorder : StripBorder 1 := ⟨0, 1, Fin.elim0, fun ξ _ => (ξ (0, 0) 0).re, 0⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X] {r : StripRep 1 X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

theorem operator_waveSection (h : IsScalarRep r J step) : r.operator J waveSection = 0 := by
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · funext k
    have e : EqOn (fun q => waveSection q 0) (fun q => (wave q.2 : ℂ)) HeegaardFloer.strip :=
      fun q hq => toSection_apply hq 0
    rw [Subsingleton.elim k 0,
      h.operator_apply (waveSection_mem.1.2.1.differentiableOn (by simp)) hp, modeOperator,
      dsWithin, dtWithin, fderivWithin_congr e (e hp),
      (hasFDerivAt_wave p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hp)]
    simp [e hp]
  · simp [StripRep.operator, hp]

/-- **The operator of the step has index one**: it is framed by one equation. -/
theorem isFraming (h : IsScalarRep r J step) :
    valueBorder.IsFraming (r.operator J) (stripSections 1) (stripTargets 1) (stripForms 1) := by
  have hlin := isLinearMap_operator r J
  have h0 : ((0, 0) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  have hw : waveSection (0, 0) 0 = 1 := by
    rw [waveSection, toSection_apply h0]
    simp [wave_zero]
  refine ⟨fun j => j.elim0, fun i => ⟨(0, 0), Complex.reCLM.comp coord, h0, rfl⟩,
    fun _ _ _ _ => rfl, fun c u _ => funext fun i => ?_, fun η hη y => ?_⟩
  · simp [valueBorder, Border.Q]
    rfl
  have : IsEmpty (Fin valueBorder.m) := inferInstanceAs (IsEmpty (Fin 0))
  have hval : ∀ x : (ℝ × ℝ → Fin 1 → ℂ) × (Fin valueBorder.m → ℝ),
      Border.extend (r.operator J) valueBorder.ψ valueBorder.Q valueBorder.M x =
        (r.operator J x.1, fun _ => (x.1 (0, 0) 0).re) := fun x =>
    Prod.ext (by simp [Border.extend]) (funext fun i => by
      simp [Border.extend, Matrix.mulVec, dotProduct]; rfl)
  obtain ⟨ξ, hξ, rfl⟩ := h.surjOn coefficient hη
  have hs : ∀ c : ℝ, r.operator J (ξ + c • waveSection) = r.operator J ξ := fun c => by
    have e1 := hlin.map_add ⟨ξ, hξ⟩ (c • ⟨waveSection, waveSection_mem⟩)
    have e2 := hlin.map_smul c ⟨waveSection, waveSection_mem⟩
    simp only [operator_waveSection h, smul_zero] at e2
    exact e1.trans (by rw [e2, add_zero])
  change Fin 1 → ℝ at y
  refine ⟨(ξ + (y 0 - (ξ (0, 0) 0).re) • waveSection, isEmptyElim), ⟨(sectionSubmodule 1).add_mem hξ
    ((sectionSubmodule 1).smul_mem _ waveSection_mem), ?_⟩, fun x hx => ?_⟩
  · rw [hval, hs]
    refine Prod.ext rfl (funext fun i => ?_)
    rw [Subsingleton.elim (α := Fin 1) i 0]
    simp [hw]
  · replace hx : x.1 ∈ stripSections 1 ∧ r.operator J x.1 = r.operator J ξ ∧
        (fun _ : Fin 1 => (x.1 (0, 0) 0).re) = y :=
      ⟨hx.1, Prod.ext_iff.1 ((hval x).symm.trans hx.2)⟩
    have hd : x.1 - ξ ∈ stripSections 1 := (sectionSubmodule 1).sub_mem hx.1 hξ
    have h1 : r.operator J (x.1 - ξ) = 0 :=
      (hlin.map_sub ⟨x.1, hx.1⟩ ⟨ξ, hξ⟩).trans (sub_eq_zero.2 hx.2.1)
    obtain ⟨c, hc, -, he⟩ := h.exists_kernel coefficient hd h1
    have hcw : x.1 - ξ = c 0 • waveSection := by
      rw [he]
      funext p
      funext k
      by_cases hp : p ∈ HeegaardFloer.strip
      · simp [waveSection, toSection, hp, eq_mul_wave hc p.2]
      · simp [waveSection, toSection, hp]
    have hc0 : c 0 = y 0 - (ξ (0, 0) 0).re := by
      have e := congrArg (fun f : ℝ × ℝ → Fin 1 → ℂ => (f (0, 0) 0).re) hcw
      have e' : (x.1 (0, 0) 0).re = y 0 := congrFun hx.2.2 (0 : Fin 1)
      simpa [hw, e'] using e.symm
    refine Prod.ext ?_ (funext isEmptyElim)
    rw [← hc0, ← hcw]
    simp

/-- The operator maps admitted unknowns to admitted right-hand sides. -/
theorem operator_mem_stripTargets (κ : Coefficient) (h : IsScalarRep r J κ.toFun)
    {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ stripSections 1) : r.operator J ξ ∈ stripTargets 1 := by
  have e : r.operator J ξ = toSection fun p =>
      Complex.I * modeOperator κ.toFun (fun q => ξ q 0) p := by
    funext p
    by_cases hp : p ∈ HeegaardFloer.strip
    · funext k
      rw [Subsingleton.elim k 0, toSection_apply hp]
      exact h.operator_apply (hξ.1.2.1.differentiableOn (by simp)) hp
    · simp [toSection, StripRep.operator, hp]
  rw [e]
  exact toSection_mem_stripTargets ((isRapid_modeOperator κ (isRapid_coord hξ.1)).const_mul _)

section Ends

/-- The coefficients `π/2` and `-π/2` of the two ends. -/
def endCoefficient (σ : ℤˣ) : Coefficient where
  toFun _ := ((σ : ℤ) : ℝ) * (π / 2)
  bound := 1
  bound_nonneg := zero_le_one
  smooth := contDiff_const
  abs_le_pi t := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos Real.pi_div_two_pos]
  bounded i := ⟨π / 2, fun t => by
    rw [iteratedDeriv_const]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> split_ifs <;>
      simp [abs_of_pos Real.pi_div_two_pos, Real.pi_div_two_pos.le]⟩
  exists_zeroMode g K δ hg hδ hδ' hK := by
    have h1 : 1 ≤ π / 2 - δ := by linarith [Real.pi_gt_three]
    obtain ⟨c, hc, hb⟩ := exists_modeSolution (m := π / 2)
      (κ := fun _ => ((σ : ℤ) : ℝ) * (π / 2)) continuous_const (by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · exact Or.inl fun _ => by simp
        · exact Or.inr fun _ => by simp) hδ.le (by linarith) hg hK
    refine ⟨c, hc, fun t => (hb t).trans ?_⟩
    rw [one_mul]
    have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
    exact mul_le_mul_of_nonneg_right (div_le_self hK0 h1) (Real.exp_nonneg _)

/-- The operators of the two ends are invertible. -/
theorem bijOn_end {σ : ℤˣ} (h : IsScalarRep r J fun _ => ((σ : ℤ) : ℝ) * (π / 2)) :
    BijOn (r.operator J) (stripSections 1) (stripTargets 1) := by
  have hlin := isLinearMap_operator r J
  refine ⟨fun ξ hξ => operator_mem_stripTargets (endCoefficient σ) h hξ, fun ξ hξ η hη e => ?_,
    h.surjOn (endCoefficient σ)⟩
  obtain ⟨c, hc, ⟨C, hC⟩, he⟩ := h.exists_kernel (endCoefficient σ)
    ((sectionSubmodule 1).sub_mem hξ hη)
    ((hlin.map_sub ⟨ξ, hξ⟩ ⟨η, hη⟩).trans (sub_eq_zero.2 e))
  have hc0 : c = 0 := eq_zero_of_modeEquation (m := π / 2)
    (κ := fun _ => ((σ : ℤ) : ℝ) * (π / 2)) continuous_const (by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact Or.inl fun _ => by simp
      · exact Or.inr fun _ => by simp) Real.pi_div_two_pos hc hC
  refine sub_eq_zero.1 (he.trans (funext fun p => funext fun k => ?_))
  simp [toSection, hc0]

/-- The potential `i a`. -/
def scalar (a : ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := (Complex.I * a) • .id ℝ _

theorem contDiff_scalar : ContDiff ℝ ∞ scalar := by
  have e : scalar = fun a : ℝ => a • (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :=
    funext fun a => by
      ext
      simp [scalar]
      ring
  rw [e]
  exact contDiff_id.smul contDiff_const

theorem norm_scalar (a : ℝ) : ‖scalar a‖ = |a| := by
  rw [scalar, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

theorem scalar_add (a b : ℝ) : scalar a + scalar b = scalar (a + b) := by
  ext
  simp [scalar]
  ring

theorem scalar_sub (a b : ℝ) : scalar a - scalar b = scalar (a - b) := by
  ext
  simp [scalar]
  ring

theorem smul_scalar (r a : ℝ) : r • scalar a = scalar (r * a) := by
  ext
  simp [scalar]
  ring

/-- A function that does not depend on time converges to itself at both ends. -/
theorem convergesAtEnd_static {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : ℝ → F)
    (σ : ℤˣ) : ConvergesAtEnd (fun p => l p.1) l σ := fun n =>
  ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩

/-- The potential of the step has the two ends. -/
theorem convergesAtEnd_step (σ : ℤˣ) : ConvergesAtEnd (fun p => scalar (step p.2))
    (fun _ => scalar (((σ : ℤ) : ℝ) * (π / 2))) σ :=
  convergesAtEnd_congr_tail (f := fun _ => scalar (((σ : ℤ) : ℝ) * (π / 2))) (R₀ := 1)
    (convergesAtEnd_static (fun _ => scalar (((σ : ℤ) : ℝ) * (π / 2))) σ) fun q _ hq => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [step_of_ge (by simpa using hq.le)]
        simp
      · rw [step_of_le (by simp at hq; linarith)]
        simp

/-- The two ends are constants `i a`, where `a` is no multiple of `π`. -/
theorem exists_eq_end (σ : ℤˣ) : ∃ a : Fin 1 → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * π) ∧
    ∀ (s : ℝ) v k, (fun _ => scalar (((σ : ℤ) : ℝ) * (π / 2))) s v k = Complex.I * a k * v k := by
  refine ⟨fun _ => ((σ : ℤ) : ℝ) * (π / 2), fun _ n h => ?_, fun s v k => by simp [scalar]⟩
  have h' : ((σ : ℤ) : ℝ) = 2 * n := by
    have := Real.pi_pos.ne'
    field_simp at h
    linarith
  have h2 : (σ : ℤ) = 2 * n := by exact_mod_cast h'
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h2 <;> omega

end Ends

end Published5.StepOperator

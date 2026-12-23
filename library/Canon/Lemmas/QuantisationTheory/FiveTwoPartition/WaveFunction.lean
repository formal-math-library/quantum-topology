import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Holomorphy
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Partition
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Osgood

/-!
# The profile as a smooth function of `ℏ` and `x`

For every `ℏ > 0` the profile is defined with a root `b` of `b + b⁻¹ = ℏ ^ (-1/2)`, the choice of
root being immaterial.  It is the restriction of a holomorphic function of `b + b⁻¹` and `x`, the
double root `b = 1` being a removable singularity, so it is smooth.

## Main results

* `QuantisationTheory.FiveTwo.waveFunction_eq`: the value at a root.
* `QuantisationTheory.FiveTwo.contDiffOn_waveFunction`, `QuantisationTheory.FiveTwo.contDiffOn_signedWaveFunction`:
  smoothness.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Complex
open AndersenKashaev hiding ne_zero_of_re_pos
open scoped Real ContDiff

namespace QuantisationTheory.FiveTwo

/-- A root `b` of `b + b⁻¹ = Q`. -/
def phiParam (Q : ℂ) : ℂ :=
  (Q + (Q ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2

/-- The integrand of the profile at a complex parameter. -/
def paramIntegrand (p : ℂ × ℂ) (t : ℝ) : ℂ :=
  waveKernel (fun w => exp (faddeevPhiLog p.1 w)) p.2 ((t : ℂ) - (p.1 + p.1⁻¹) / 4 * I)

/-- The profile as a function of `Q = b + b⁻¹` and `x`. -/
def waveFunctionC (q : ℂ × ℂ) : ℂ :=
  exp (-(π * I / 3)) * ∫ t : ℝ, paramIntegrand (phiParam q.1, q.2) t

/-- The profile as a function of `ℏ` and `x`. -/
def waveFunction (ħ x : ℝ) : ℂ :=
  waveFunctionC (((√ħ)⁻¹ : ℝ), (x : ℂ))

/-- A root of `b + b⁻¹ = Q` has positive real part if `Q` has. -/
theorem re_pos_of_add_inv_eq {b Q : ℂ} (h : b + b⁻¹ = Q) (hQ : 0 < Q.re) : 0 < b.re := by
  have e : b.re * (1 + (Complex.normSq b)⁻¹) = Q.re := by
    rw [← h, Complex.add_re, Complex.inv_re]
    ring
  exact pos_of_mul_pos_left (e.symm ▸ hQ) (by have := Complex.normSq_nonneg b; positivity)

/-- Half of `Q` plus a square root of `Q ^ 2 - 4` is a root. -/
theorem half_add_root_spec {Q s : ℂ} (hs : s * s = Q ^ 2 - 4) :
    (Q + s) / 2 + ((Q + s) / 2)⁻¹ = Q := by
  have h : (Q + s) / 2 * ((Q - s) / 2) = 1 := by linear_combination (-(1 / 4 : ℂ)) * hs
  rw [inv_eq_of_mul_eq_one_right h]
  ring

/-- The square root is one. -/
theorem cpow_half_mul_self (x : ℂ) : x ^ (1 / 2 : ℂ) * x ^ (1 / 2 : ℂ) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← cpow_add _ _ hx]
    norm_num

/-- `phiParam Q` is a root. -/
theorem phiParam_spec (Q : ℂ) : phiParam Q + (phiParam Q)⁻¹ = Q :=
  half_add_root_spec (cpow_half_mul_self _)

/-- The integrand does not depend on the root. -/
theorem paramIntegrand_root {b b' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) (h : b + b⁻¹ = b' + b'⁻¹)
    (x : ℂ) : paramIntegrand (b, x) = paramIntegrand (b', x) := by
  have hcases : b = b' ∨ b = b'⁻¹ := by
    have h0 : (b - b') * (b - b'⁻¹) = 0 := by
      have e1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
      have e2 : b' * b'⁻¹ = 1 := mul_inv_cancel₀ hb'
      linear_combination b * h - e1 + e2
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1)
  funext t
  rcases hcases with rfl | rfl
  · rfl
  · simp only [paramIntegrand, faddeevPhiLog_inv, inv_inv, add_comm b'⁻¹]

/-- **At a root the profile is the profile of `b`.** -/
theorem waveFunction_eq {b : ℂ} (hb : IsParameter b) (x : ℝ) :
    waveFunction (((b + b⁻¹).re ^ 2)⁻¹) x = waveProfile b x := by
  have h := hb.halfWidth_pos
  have hQ : (√(((b + b⁻¹).re ^ 2)⁻¹))⁻¹ = 2 * halfWidth b := by
    rw [(inv_sq_eq hb).2, inv_inv]
  have hsum := phiParam_spec ((2 * halfWidth b : ℝ) : ℂ)
  have hre := re_pos_of_add_inv_eq hsum (by rw [Complex.ofReal_re]; positivity)
  rw [waveFunction, waveFunctionC, hQ]
  dsimp only
  rw [paramIntegrand_root (ne_zero_of_re_pos hre) (b' := b)
    (AndersenKashaev.ne_zero_of_re_pos hb.re_pos) (hsum.trans hb.add_inv_eq.symm)]
  rw [waveProfile, lineIntegral, mul_assoc (exp (-(π * I / 3))), ← integral_const_mul
    (exp (-(π * I * (x : ℂ) ^ 2)))]
  congr 2
  funext t
  have hz : (t : ℂ) - (b + b⁻¹) / 4 * I =
      (t : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I := by
    rw [hb.add_inv_eq]; push_cast; ring
  have hΦ : ∀ r : ℝ, exp (faddeevPhiLog b ((r : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I)) =
      faddeevPhiC b ((r : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I) := fun r =>
    (hb.faddeevPhiC_eq (hb.abs_im_lt (by norm_num))).symm
  simp only [paramIntegrand, hz, waveKernel, lineKernel]
  rw [show (t : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I + x = ((t + x : ℝ) : ℂ) +
      halfWidth b * (-(1 / 2) : ℝ) * I by push_cast; ring,
    show (t : ℂ) + halfWidth b * (-(1 / 2) : ℝ) * I - x = ((t - x : ℝ) : ℂ) +
      halfWidth b * (-(1 / 2) : ℝ) * I by push_cast; ring, hΦ, hΦ, hΦ,
    mul_div_assoc', ← exp_add]
  congr 1
  · congr 1
    push_cast; ring
  · simp only [ofReal_zero, mul_zero, zero_mul, add_zero]
    congr 2 <;> (congr 1; push_cast; ring)

/-- The region of parameters and arguments. -/
def paramDomain : Set (ℂ × ℂ) :=
  {p | 0 < p.1.re ∧ |p.2.im| < width p.1 / 80}

/-- **The integral is holomorphic in the parameter and the argument.** -/
theorem differentiableAt_integral_paramIntegrand {p : ℂ × ℂ} (hp : p ∈ paramDomain) :
    DifferentiableAt ℂ (fun q => ∫ t : ℝ, paramIntegrand q t) p := by
  obtain ⟨hb, hx⟩ := hp
  set W := width p.1 with hW
  have hW0 : 0 < W := width_pos hb
  obtain ⟨ε₁, C, hε₁, hC⟩ := exists_abs_re_faddeevPhiLog_le_nhds hb (s := 3 / 5) (by norm_num)
  have hw : ContinuousAt (fun q : ℂ × ℂ => width q.1) p :=
    (continuousAt_width hb).comp continuousAt_fst
  set M := |(p.1 + p.1⁻¹).im| + 1
  have hM : ContinuousAt (fun q : ℂ × ℂ => |(q.1 + q.1⁻¹).im|) p :=
    (Complex.continuous_im.continuousAt.comp (continuousAt_fst.add
      (continuousAt_fst.inv₀ (ne_zero_of_re_pos hb)))).abs
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ∈ closedBall p.1 ε₁ ∧
      |q.2.im| < width q.1 / 80 ∧ W / 2 < width q.1 ∧ |(q.1 + q.1⁻¹).im| < M := by
    filter_upwards [continuousAt_fst.eventually (closedBall_mem_nhds p.1 hε₁),
      ((Complex.continuous_im.comp continuous_snd).continuousAt.abs).eventually_lt
        (hw.div_const 80) hx,
      continuousAt_const.eventually_lt hw (by linarith : W / 2 < width p.1),
      hM.eventually_lt continuousAt_const (lt_add_one _)] with q h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine differentiableAt_integral_of_dominated_pair hr
    (bound := fun t : ℝ =>
      Real.exp (3 * C + 2 * π * (W / 80 * M)) *
        Real.exp (-(2 * π * (W / 80)) * |t|))
    (fun q hq => ?_) ((StateIntegral.integrable_exp_neg_mul_abs (by positivity)).const_mul _)
    fun t q hq => ?_
  · obtain ⟨h1, h2, -, -⟩ := hball q hq
    have hre := (hC q.1 h1).1
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_)
    have hd : ∀ w : ℂ, |w.im| < width q.1 / 2 →
        ContinuousAt (fun v => exp (faddeevPhiLog q.1 v)) w := fun w hw' =>
      (ContinuousAt.comp (g := fun s : ℂ × ℂ => faddeevPhiLog s.1 s.2)
        (f := fun v : ℂ => (q.1, v))
        (differentiableAt_faddeevPhiLog_pair hre (p := (q.1, w)) hw').continuousAt
        (by fun_prop)).cexp
    have him : ((q.1 + q.1⁻¹) / 4 * I).im = width q.1 / 4 := by simp [width]
    have hwp := width_pos hre
    obtain ⟨i1, i2⟩ := abs_lt.1 h2
    unfold paramIntegrand waveKernel
    refine ContinuousAt.div (by fun_prop)
      (((ContinuousAt.comp (g := fun v => exp (faddeevPhiLog q.1 v)) (hd _ ?_) (by fun_prop)).mul
        (ContinuousAt.comp (g := fun v => exp (faddeevPhiLog q.1 v)) (hd _ ?_) (by fun_prop))).mul
        (ContinuousAt.comp (g := fun v => exp (faddeevPhiLog q.1 v)) (hd _ ?_) (by fun_prop)))
      (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (exp_ne_zero _)) <;>
    · simp only [add_im, sub_im, ofReal_im, him]
      rw [abs_lt]; constructor <;> linarith
  obtain ⟨h1, h2, h3, h4⟩ := hball q hq
  have hre := (hC q.1 h1).1
  set V := width q.1 with hV
  have hwp : 0 < V := width_pos hre
  obtain ⟨i1, i2⟩ := abs_lt.1 h2
  set z : ℂ := (t : ℂ) - (q.1 + q.1⁻¹) / 4 * I with hz
  have hzim : z.im = -(V / 4) := by simp [z, V, width]
  have hzre : z.re = t + (q.1 + q.1⁻¹).im / 4 := by simp [z]
  have hne := ne_zero_of_re_pos hre
  refine ⟨?_, ?_⟩
  · have hd : ∀ {f : ℂ × ℂ → ℂ}, DifferentiableAt ℂ f q → |(f q).im| < V / 2 →
        DifferentiableAt ℂ (fun s : ℂ × ℂ => exp (faddeevPhiLog s.1 (f s))) q := fun {f} hf hl =>
      (DifferentiableAt.comp (g := fun s : ℂ × ℂ => faddeevPhiLog s.1 s.2)
        (f := fun s : ℂ × ℂ => (s.1, f s)) q
        (differentiableAt_faddeevPhiLog_pair hre (p := (q.1, f q)) hl)
        (differentiableAt_fst.prodMk hf)).cexp
    have hz' : DifferentiableAt ℂ (fun s : ℂ × ℂ => (t : ℂ) - (s.1 + s.1⁻¹) / 4 * I) q := by
      fun_prop (disch := exact hne)
    have hnum : DifferentiableAt ℂ (fun s : ℂ × ℂ =>
        exp (π * I * (((t : ℂ) - (s.1 + s.1⁻¹) / 4 * I) ^ 2 - s.2 ^ 2))) q := by
      fun_prop (disch := exact hne)
    have hden := ((hd (hz'.add differentiableAt_snd) ?_).mul
      (hd (hz'.sub differentiableAt_snd) ?_)).mul (hd hz' ?_)
    · simpa only [paramIntegrand, waveKernel, div_eq_mul_inv] using! hnum.mul (hden.inv
        (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (exp_ne_zero _)))
    all_goals
      simp only [Pi.add_apply, Pi.sub_apply, add_im, sub_im, ← hz, hzim]
      rw [abs_lt]; constructor <;> linarith
  · have hb1 := abs_le.1 ((hC q.1 h1).2 (z + q.2) (by
      rw [add_im, hzim, abs_le]; constructor <;> linarith))
    have hb2 := abs_le.1 ((hC q.1 h1).2 (z - q.2) (by
      rw [sub_im, hzim, abs_le]; constructor <;> linarith))
    have hb3 := abs_le.1 ((hC q.1 h1).2 z (by rw [hzim, abs_le]; constructor <;> linarith))
    simp only [add_re, sub_re, add_im, sub_im] at hb1 hb2
    have e : ‖paramIntegrand q t‖ = Real.exp ((π * I * (z ^ 2 - q.2 ^ 2)).re -
        ((faddeevPhiLog q.1 (z + q.2)).re + (faddeevPhiLog q.1 (z - q.2)).re +
          (faddeevPhiLog q.1 z).re)) := by
      rw [paramIntegrand, waveKernel, ← hz, ← exp_add, ← exp_add, ← exp_sub, norm_exp, sub_re,
        add_re, add_re]
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hrate := waveRate_horizontal_le (σ := z.im) (lam := 0) (by rw [hzim, abs_zero]; linarith)
      z.re q.2.re
    have hsub := waveRate_sub_le z.im 0 z.im q.2.im 0 z.re q.2.re
    rw [sub_self, abs_zero, zero_add, sub_zero] at hsub
    have htot : waveRate z.im q.2.im 0 z.re q.2.re ≤ -(V / 40 * |z.re|) := by
      rw [abs_zero, sub_zero, hzim] at hrate
      rw [hzim] at hsub ⊢
      have h5 : 4 * |q.2.im| ≤ V / 20 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h5 (add_nonneg (abs_nonneg z.re) (abs_nonneg q.2.re)),
        mul_nonneg hwp.le (abs_nonneg q.2.re), mul_nonneg hwp.le (abs_nonneg z.re)]
    have hA : |t| - M ≤ |z.re| := by
      rw [hzre]
      have h6 := abs_sub_abs_le_abs_sub t (-((q.1 + q.1⁻¹).im / 4))
      rw [abs_neg, sub_neg_eq_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h6
      linarith [abs_nonneg (q.1 + q.1⁻¹).im]
    have hB : W / 80 * (|t| - M) ≤ V / 40 * |z.re| :=
      (mul_le_mul_of_nonneg_left hA (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have hbnd := mul_le_mul_of_nonneg_left (htot.trans (neg_le_neg hB)) Real.two_pi_pos.le
    have hgauss : (π * I * (z ^ 2 - q.2 ^ 2)).re =
        2 * π * (q.2.re * q.2.im - z.re * z.im) := by
      simp [pow_two, mul_re, mul_im]; ring
    rw [hgauss]
    simp only [waveRate, zero_mul, sub_zero] at hbnd
    nlinarith [hb1.1, hb2.1, hb3.1]

/-- The region of `Q` and `x`. -/
def waveDomain : Set (ℂ × ℂ) :=
  {q | 0 < q.1.re ∧ |q.2.im| < q.1.re / 80}

/-- The region is open. -/
theorem isOpen_waveDomain : IsOpen waveDomain :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
      ((Complex.continuous_re.comp continuous_fst).div_const 80))

/-- A root over a point of the region lies in the region of parameters. -/
theorem root_mem_paramDomain {q : ℂ × ℂ} (hq : q ∈ waveDomain) {b : ℂ} (hb : b + b⁻¹ = q.1) :
    (b, q.2) ∈ paramDomain :=
  ⟨re_pos_of_add_inv_eq hb hq.1, by rw [width, ← Complex.add_re, hb]; exact hq.2⟩

/-- The function is continuous on the whole region, the double root included. -/
theorem continuousOn_waveFunctionC : ContinuousOn waveFunctionC waveDomain := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  have hG : ∀ {β : ℂ → ℂ}, β q.1 + (β q.1)⁻¹ = q.1 → ContinuousAt β q.1 →
      ContinuousAt (fun s : ℂ × ℂ => ∫ t : ℝ, paramIntegrand (β s.1, s.2) t) q := fun {β} h hc =>
    ContinuousAt.comp (g := fun p => ∫ t : ℝ, paramIntegrand p t)
      (f := fun s : ℂ × ℂ => (β s.1, s.2))
      (differentiableAt_integral_paramIntegrand (root_mem_paramDomain hq h)).continuousAt
      ((hc.comp continuousAt_fst).prodMk continuousAt_snd)
  set s₀ := (q.1 ^ 2 - 4) ^ (1 / 2 : ℂ) with hs₀
  rcases eq_or_ne (q.1 ^ 2 - 4) 0 with h0 | h0
  · refine continuousAt_const.mul (hG (phiParam_spec _) ?_)
    have h2 : ContinuousAt (fun Q : ℂ => (Q ^ 2 - 4) ^ (1 / 2 : ℂ)) q.1 :=
      ContinuousAt.comp (g := fun w : ℂ × ℂ => w.1 ^ w.2)
        (f := fun Q : ℂ => (Q ^ 2 - 4, (1 / 2 : ℂ)))
        (by rw [h0]; exact continuousAt_cpow_zero_of_re_pos (by norm_num)) (by fun_prop)
    unfold phiParam
    exact (continuousAt_id.add h2).div_const 2
  · set β : ℂ → ℂ := fun Q => (Q + s₀ * ((Q ^ 2 - 4) / (q.1 ^ 2 - 4)) ^ (1 / 2 : ℂ)) / 2
    have hβ : ∀ Q, β Q + (β Q)⁻¹ = Q := fun Q => half_add_root_spec (by
      rw [mul_mul_mul_comm, hs₀, cpow_half_mul_self, cpow_half_mul_self, mul_div_cancel₀ _ h0])
    have hβc : ContinuousAt β q.1 := by
      refine (continuousAt_id.add (continuousAt_const.mul ?_)).div_const 2
      exact ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
        (f := fun Q : ℂ => (Q ^ 2 - 4) / (q.1 ^ 2 - 4))
        (continuousAt_cpow_const (by rw [div_self h0]; exact one_mem_slitPlane)) (by fun_prop)
    refine ((hG (hβ _) hβc).const_mul (exp (-(π * I / 3)))).congr ?_
    filter_upwards [isOpen_waveDomain.mem_nhds hq] with s hs
    rw [waveFunctionC, paramIntegrand_root (ne_zero_of_re_pos
      (re_pos_of_add_inv_eq (hβ _) hs.1)) (ne_zero_of_re_pos
      (re_pos_of_add_inv_eq (phiParam_spec _) hs.1)) ((hβ _).trans (phiParam_spec _).symm)]

/-- **The profile is holomorphic** in `Q` and `x` on the whole region. -/
theorem differentiableOn_waveFunctionC : DifferentiableOn ℂ waveFunctionC waveDomain := by
  refine StableMappingClass.Moduli.differentiableOn_of_continuousOn_diff_hyperplanes
    (fun _ : Unit => ContinuousLinearMap.fst ℂ ℂ ℂ) (fun _ => 2)
    (fun _ h => by simpa using congrArg (fun l : ℂ × ℂ →L[ℂ] ℂ => l (1, 0)) h) isOpen_waveDomain
    continuousOn_waveFunctionC fun q hq => DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hq, hne⟩ := hq
  have h0 : q.1 ^ 2 - 4 ≠ 0 := fun h => by
    have h' : (q.1 - 2) * (q.1 + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with e | e
    · exact hne (Set.mem_iUnion.2 ⟨(), by simpa [sub_eq_zero] using e⟩)
    · have := hq.1
      rw [eq_neg_of_add_eq_zero_left e] at this
      norm_num at this
  set s₀ := (q.1 ^ 2 - 4) ^ (1 / 2 : ℂ) with hs₀
  set β : ℂ → ℂ := fun Q => (Q + s₀ * ((Q ^ 2 - 4) / (q.1 ^ 2 - 4)) ^ (1 / 2 : ℂ)) / 2
  have hβ : ∀ Q, β Q + (β Q)⁻¹ = Q := fun Q => half_add_root_spec (by
    rw [mul_mul_mul_comm, hs₀, cpow_half_mul_self, cpow_half_mul_self, mul_div_cancel₀ _ h0])
  have hβd : DifferentiableAt ℂ β q.1 := by
    refine (differentiableAt_id.add ((DifferentiableAt.cpow (by fun_prop)
      (differentiableAt_const _) ?_).const_mul s₀)).div_const 2
    rw [div_self h0]
    exact one_mem_slitPlane
  have hd : DifferentiableAt ℂ
      (fun s : ℂ × ℂ => exp (-(π * I / 3)) * ∫ t : ℝ, paramIntegrand (β s.1, s.2) t) q :=
    (DifferentiableAt.comp (g := fun p => ∫ t : ℝ, paramIntegrand p t)
      (f := fun s : ℂ × ℂ => (β s.1, s.2)) q
      (differentiableAt_integral_paramIntegrand (root_mem_paramDomain hq (hβ _)))
      ((hβd.comp q differentiableAt_fst).prodMk differentiableAt_snd)).const_mul _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_waveDomain.mem_nhds hq] with s hs
  rw [waveFunctionC, paramIntegrand_root (ne_zero_of_re_pos
    (re_pos_of_add_inv_eq (phiParam_spec _) hs.1)) (ne_zero_of_re_pos
    (re_pos_of_add_inv_eq (hβ _) hs.1)) ((phiParam_spec _).trans (hβ _).symm)]

/-- **The profile is smooth** in `ℏ > 0` and `x`. -/
theorem contDiffOn_waveFunction :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => waveFunction q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ waveFunctionC waveDomain :=
    (StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_waveDomain
      differentiableOn_waveFunctionC).restrict_scalars ℝ
  refine ContDiffOn.comp (g := waveFunctionC)
    (f := fun q : ℝ × ℝ => ((((√q.1)⁻¹ : ℝ) : ℂ), (q.2 : ℂ))) h1 ?_ fun q hq => ?_
  · refine ContDiffOn.prodMk (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
      (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd)
    exact (contDiffOn_fst.sqrt fun q hq => ne_of_gt hq.1).inv
      fun q hq => (Real.sqrt_pos.2 hq.1).ne'
  · have h : 0 < (√q.1)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hq.1)
    exact ⟨by simpa using h, by simpa using h⟩

/-- The profile of the knot of sign `s`. -/
def signedWaveFunction (s : ℤˣ) (ħ x : ℝ) : ℂ :=
  if s = 1 then waveFunction ħ x else starRingEnd ℂ (waveFunction ħ x)

/-- The signed profile is smooth. -/
theorem contDiffOn_signedWaveFunction (s : ℤˣ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => signedWaveFunction s q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  unfold signedWaveFunction
  split_ifs
  · exact contDiffOn_waveFunction
  · exact Complex.conjCLE.contDiff.comp_contDiffOn contDiffOn_waveFunction

/-- At a root the signed profile is that of `b`. -/
theorem signedWaveFunction_eq {b : ℂ} (hb : IsParameter b) (s : ℤˣ) (x : ℝ) :
    signedWaveFunction s (((b + b⁻¹).re ^ 2)⁻¹) x = signedProfile s b x := by
  rw [signedWaveFunction, signedProfile, waveFunction_eq hb]

end QuantisationTheory.FiveTwo

end

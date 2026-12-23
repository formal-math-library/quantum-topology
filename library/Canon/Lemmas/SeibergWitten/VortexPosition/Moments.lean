/-
The moments of the zeros of sections that are near the pullback of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.VortexPosition.Curvature
import Canon.Lemmas.SeibergWitten.VortexPosition.Fibre

/-!
# The moments of the zeros

Let sections that nearly obey the vortex equations tend to the pullback of a vortex `P exp u` on the
plane. Then the two-form of their zeros on the complex line of the points `(l z, z)` tends weakly
to a smooth function. Its moments are the power sums of the roots of `P`.

## Main definition

* `SeibergWitten.VortexPosition.windingPotential`: the potential of the two-form for a vortex.

## Main results

* `SeibergWitten.VortexPosition.tendsto_integral_windingForm`: the limit of the two-form.
* `SeibergWitten.VortexPosition.exists_tendsto_moment`: **the moments.**
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Polynomial Set Topology
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexPosition

section Limit

variable {P : ℂ[X]} {u : ℂ → ℂ} {z : ℂ}

/-- The derivative of the logarithm of the length of a polynomial. -/
private theorem wirtinger_log_norm_eval (hz : P.eval z ≠ 0) :
    wirtinger (fun y => (Real.log ‖P.eval y‖ : ℂ)) z = P.derivative.eval z / P.eval z / 2 := by
  have h1 : DifferentiableAt ℝ (fun x : ℂ => (Real.log ‖x‖ : ℂ)) (P.eval z) :=
    ofRealCLM.differentiableAt.comp _ (((contDiffAt_norm ℝ hz).differentiableAt
      one_ne_zero).log (norm_ne_zero_iff.2 hz))
  have h2 := (wirtinger_comp h1 (P.differentiable.restrictScalars ℝ z)).1
  have h3 := wirtinger_of_differentiableAt (f := fun y => P.eval y) (z := z) P.differentiableAt
  rw [(wirtinger_log_norm hz).1, h3.1, h3.2, map_zero, mul_zero, add_zero, Polynomial.deriv] at h2
  refine h2.trans ?_
  field_simp

/-- The potential of the two-form of the zeros of a vortex. -/
def windingPotential (P : ℂ[X]) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cutLog (‖P.eval z * exp (u z)‖ ^ 2) / 2 - (u z).re : ℝ)

private theorem contDiff_windingPotential (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (windingPotential P u) := by
  have h1 : ContDiff ℝ ∞ fun z => P.eval z := P.differentiable.contDiff.restrict_scalars ℝ
  exact ofRealCLM.contDiff.comp (((contDiff_cutLog.comp ((h1.mul hu.cexp).norm_sq ℝ)).div_const
    2).sub (reCLM.contDiff.comp hu))

/-- Off the zeros the potential is the logarithm, up to a function of the length. -/
private theorem cutLog_sub_eq (hz : P.eval z ≠ 0) : (cutLog (‖P.eval z * exp (u z)‖ ^ 2) -
    2 * Real.log ‖P.eval z * exp (u z)‖ : ℝ) =
      2 * windingPotential P u z + -2 * (Real.log ‖P.eval z‖ : ℂ) := by
  rw [windingPotential, norm_mul, norm_exp, Real.log_mul (norm_ne_zero_iff.2 hz)
    (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring

/-- The two-form of the zeros of a vortex is smooth at the zeros. -/
private theorem integral_potential (hP : P ≠ 0) (hu : ContDiff ℝ ∞ u) {X : ℂ → ℂ}
    (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X) (hs : ∀ z ∈ tsupport X, P.eval z ≠ 0) :
    2 * ∫ z, (cutLog (‖P.eval z * exp (u z)‖ ^ 2) - 2 * Real.log ‖P.eval z * exp (u z)‖ : ℝ) *
      wirtinger (wirtingerBar X) z =
        4 * ∫ z, wirtingerBar (wirtinger (windingPotential P u)) z * X z := by
  set V : Set ℂ := {z | P.eval z ≠ 0} with hVdef
  have hV : IsOpen V := isOpen_ne_fun P.continuous continuous_const
  have hS := contDiff_windingPotential (P := P) hu
  have hS' := contDiff_wirtinger hS
  have h2 := contDiff_wirtinger hX
  have h3 := hasCompactSupport_wirtinger hc
  have h4 := (tsupport_wirtinger_subset X).2
  set l : ℂ → ℂ := fun z => (Real.log ‖P.eval z‖ : ℂ) with hl
  have hls : ContDiffOn ℝ ∞ l V := ofRealCLM.contDiff.comp_contDiffOn
    ((((P.differentiable.contDiff.restrict_scalars ℝ).contDiffOn).norm ℝ fun y hy => hy).log
      fun y hy => norm_ne_zero_iff.2 hy)
  set F : ℂ → ℂ := fun z => 2 * windingPotential P u z + -2 * l z
  have hFs : ContDiffOn ℝ ∞ F V :=
    (contDiffOn_const.mul hS.contDiffOn).add (contDiffOn_const.mul hls)
  have h5 : ∫ z, (cutLog (‖P.eval z * exp (u z)‖ ^ 2) - 2 * Real.log ‖P.eval z * exp (u z)‖ : ℝ) *
      wirtinger (wirtingerBar X) z = ∫ z, F z * wirtinger (wirtingerBar X) z := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport X
    · simp only [cutLog_sub_eq (hs z hz), F, hl]
    · have h6 := (wirtinger_of_notMem_tsupport fun h => hz (h4 h)).1
      simp only [h6, mul_zero]
  have h6 : ∫ z, wirtinger F z * wirtingerBar X z =
      ∫ z, (2 * (wirtinger (windingPotential P u) z * wirtingerBar X z) -
        P.derivative.eval z / P.eval z * wirtingerBar X z) := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport X
    · have h7 := hS.differentiable (by simp) z
      have h8 := (hls.contDiffAt (hV.mem_nhds (hs z hz))).differentiableAt (by simp)
      have h9 : wirtinger l z = _ := wirtinger_log_norm_eval (hs z hz)
      simp only [F]
      rw [(wirtinger_add (h7.const_mul 2) (h8.const_mul (-2))).1, (wirtinger_const_mul _ h7).1,
        (wirtinger_const_mul _ h8).1, h9]
      ring
    · simp only [(wirtinger_of_notMem_tsupport hz).2, mul_zero, sub_self]
  have h7 := integral_derivative_div_mul hP hX hc fun z hz h => hs z (h4 h) hz
  have h8 : (P.roots.map X).sum = 0 := Multiset.sum_eq_zero fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact image_eq_zero_of_notMem_tsupport fun h => hs a h ((Polynomial.mem_roots hP).1 ha)
  have h9 : ContinuousOn (fun z => P.derivative.eval z / P.eval z) V :=
    P.derivative.continuous.continuousOn.div P.continuous.continuousOn fun z hz => hz
  rw [h5, (integral_mul_wirtinger hV hFs h2.2 h3.2 (h4.trans hs)).1, h6, integral_sub
    ((integrable_mul_of_tsupport_subset isOpen_univ hS'.1.continuous.continuousOn h2.2.continuous
      h3.2 (subset_univ _)).const_mul 2) (integrable_mul_of_tsupport_subset hV h9 h2.2.continuous
        h3.2 (h4.trans hs)), h7, h8, integral_const_mul, (integral_mul_wirtinger isOpen_univ
          hS'.1.contDiffOn hX hc (subset_univ _)).2]
  ring

end Limit

section Sequence

variable {κ K : ℝ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {l : ℕ → ℂ} {L : ℝ} (hκ : 0 < κ) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsNearPullback κ K (δ n) (R n) (w n) (A n)) (hl : ∀ n, ‖l n‖ ≤ L)

private theorem norm_line_le {l : ℂ} {L : ℝ} (hl : ‖l‖ ≤ L) (z : ℂ) :
    ‖((l * z, z) : ℂ × ℂ)‖ ≤ (L + 1) * ‖z‖ := by
  have h1 := norm_nonneg z
  have h2 := mul_le_mul_of_nonneg_right hl h1
  have h3 : 0 ≤ L * ‖z‖ := (mul_nonneg (norm_nonneg l) h1).trans h2
  rw [Prod.norm_def, norm_mul, add_mul, one_mul]
  exact max_le (by linarith) (by linarith)

private theorem mem_ball_line {l z : ℂ} {L B R : ℝ} (hl : ‖l‖ ≤ L) (hR : (L + 1) * B ≤ R)
    (hz : z ∈ ball 0 B) : (l * z, z) ∈ ball (0 : ℂ × ℂ) R := by
  have h1 : 0 < L + 1 := by linarith [(norm_nonneg l).trans hl]
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_line_le hl z).trans_lt ((mul_lt_mul_of_pos_left hz h1).trans_le hR)

include hδ hR h hl in
/-- **The two-form of the zeros** on complex lines tends to that of the vortex, off the zeros. -/
private theorem tendsto_integral_windingForm_of_ne {P : ℂ[X]} {u : ℂ → ℂ} (hP : P ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hv : ∀ B, TendstoUniformlyOn (fun n z => ‖w n (l n * z, z)‖)
      (fun z => ‖P.eval z * exp (u z)‖) atTop (closedBall 0 B)) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hc : HasCompactSupport X) (hs : ∀ z ∈ tsupport X, P.eval z ≠ 0) :
    Tendsto (fun n => ∫ z, (2 * Real.pi *
      windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℝ) * X z) atTop
        (𝓝 (4 * ∫ z, wirtingerBar (wirtinger (windingPotential P u)) z * X z)) := by
  obtain ⟨B, hB⟩ := hc.isCompact.isBounded.subset_ball 0
  have hα : Continuous fun z => ‖P.eval z * exp (u z)‖ :=
    (P.continuous.mul hu.continuous.cexp).norm
  obtain ⟨m, hm, hmα⟩ := hc.isCompact.exists_forall_le' hα.continuousOn
    fun z hz => norm_pos_iff.2 (mul_ne_zero (hs z hz) (exp_ne_zero _))
  have hsB : tsupport X ⊆ closedBall 0 B := hB.trans ball_subset_closedBall
  have e1 : ∀ᶠ n in atTop, ∀ z ∈ tsupport X, m / 2 ≤ ‖w n (l n * z, z)‖ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hv B) (m / 2) (half_pos hm)] with n hn z hz
    have h1 := (abs_lt.1 (hn z (hsB hz))).2
    linarith [hmα z hz]
  have e2 : ∀ᶠ n in atTop, (L + 1) * B ≤ R n := hR.eventually_ge_atTop _
  have e3 : ∀ᶠ n in atTop, δ n ≤ 1 := (hδ.eventually_lt_const one_pos).mono fun n hn => hn.le
  have h2 := contDiff_wirtinger hX
  have h3 := hasCompactSupport_wirtinger hc
  set Y : ℂ → ℂ := wirtinger (wirtingerBar X) with hY
  have hYc : HasCompactSupport Y := (hasCompactSupport_wirtinger h3.2).1
  have hYs : Continuous Y := (contDiff_wirtinger h2.2).1.continuous
  have hYX : tsupport Y ⊆ tsupport X :=
    (tsupport_wirtinger_subset _).1.trans (tsupport_wirtinger_subset X).2
  -- the errors
  have h4 : Tendsto (fun n => (∫ z, (2 * Real.pi *
      windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℝ) * X z) -
        2 * ∫ z, (cutLog (‖w n (l n * z, z)‖ ^ 2) - 2 * Real.log ‖w n (l n * z, z)‖ : ℝ) * Y z)
          atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => δ n * (L + 1) / (m / 2) *
      ∫ z, (‖wirtinger X z‖ + ‖wirtingerBar X z‖)) ?_ ?_
    · filter_upwards [e1, e2] with n h1 h2
      refine norm_integral_windingForm_sub_le isOpen_ball (h n).contDiffOn (h n).contDiffOn_form
        hX hc (fun z hz => mem_ball_line (hl n) h2 (hB hz)) (half_pos hm) h1 fun z hz => ?_
      have h5 := (h n).norm_sub_le _ (mem_ball_line (hl n) h2 (hB hz)) (l n, 1)
      rw [show I • ((l n, 1) : ℂ × ℂ) = (l n * I, I) by simp [mul_comm]] at h5
      refine h5.trans (mul_le_mul_of_nonneg_left (by simpa using norm_line_le (hl n) 1) ?_)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h5) (norm_pos_iff.2 (by simp))
    · simpa using ((hδ.mul_const (L + 1)).div_const (m / 2)).mul_const
        (∫ z, (‖wirtinger X z‖ + ‖wirtingerBar X z‖))
  -- the limit
  have h5 : ContinuousOn (fun t : ℝ => cutLog (t ^ 2) - 2 * Real.log t) (Ioi 0) :=
    (contDiff_cutLog.continuous.comp (continuous_pow 2)).continuousOn.sub
      (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => ht.ne'))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m / 2) (b := 2)).exists_bound_of_continuousOn
    (h5.mono fun t ht => (half_pos hm).trans_le ht.1)
  have h6 : Tendsto (fun n => ∫ z, (cutLog (‖w n (l n * z, z)‖ ^ 2) -
      2 * Real.log ‖w n (l n * z, z)‖ : ℝ) * Y z) atTop (𝓝 (∫ z,
        (cutLog (‖P.eval z * exp (u z)‖ ^ 2) - 2 * Real.log ‖P.eval z * exp (u z)‖ : ℝ) *
          Y z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ‖Y z‖) ?_ ?_
      ((hYs.integrable_of_hasCompactSupport hYc).norm.const_mul C) (.of_forall fun z => ?_)
    · filter_upwards [e1, e2] with n h1 h2
      have h7 := (contDiffOn_line (h n).contDiffOn (l n)).continuousOn
      refine (integrable_mul_of_tsupport_subset
        (h7.isOpen_inter_preimage (isOpen_line isOpen_ball (l n)) isOpen_compl_singleton)
          (continuous_ofReal.comp_continuousOn (h5.comp (h7.mono inter_subset_left).norm
            fun z hz => norm_pos_iff.2 hz.2)) hYs hYc fun z hz => ⟨mem_ball_line (hl n) h2
              (hB (hYX hz)), ?_⟩).aestronglyMeasurable
      exact norm_pos_iff.1 ((half_pos hm).trans_le (h1 z (hYX hz)))
    · filter_upwards [e1, e2, e3] with n h1 h2 h3
      refine .of_forall fun z => ?_
      by_cases hz : z ∈ tsupport Y
      · rw [norm_mul, norm_real]
        refine mul_le_mul_of_nonneg_right (hC _ ⟨h1 z (hYX hz), ?_⟩) (norm_nonneg _)
        linarith [(h n).norm_le _ (mem_ball_line (hl n) h2 (hB (hYX hz)))]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · by_cases hz : z ∈ tsupport Y
      · have h7 := (hv B).tendsto_at (hsB (hYX hz))
        have h8 := (h5.continuousAt (Ioi_mem_nhds (hm.trans_le (hmα z (hYX hz))))).tendsto.comp h7
        exact (continuous_ofReal.continuousAt.tendsto.comp h8).mul_const _
      · simp [image_eq_zero_of_notMem_tsupport hz]
  have h7 := h4.add (h6.const_mul 2)
  rw [integral_potential hP hu hX hc hs, zero_add] at h7
  exact h7.congr fun n => sub_add_cancel _ _

/-- The two-form of the zeros is bounded on complex lines. -/
private theorem abs_windingForm_le {δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {l : ℂ}
    {p : ℂ × ℂ} (h : IsNearPullback κ K δ R w A) (hκ : 0 < κ) (hδ : δ ≤ 1) (hp : p ∈ ball 0 R)
    (hl : ‖l‖ ≤ L) : |2 * Real.pi * windingForm w A p ![(l, 1), (l * I, I)]| ≤
      (32 * K ^ 2 + 10 * κ + 70) * (L + 1) ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hl
  have h1 : ‖((l, 1) : ℂ × ℂ)‖ ≤ L + 1 := by simpa using norm_line_le hl 1
  have h1' : ‖((l * I, I) : ℂ × ℂ)‖ ≤ L + 1 := by simpa using norm_line_le hl I
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (h.norm_covariantDeriv_le p hp (0, 1))) (norm_pos_iff.2 (by simp))
  have h2 := (h.norm_covariantDeriv_le p hp (l, 1)).trans (mul_le_mul_of_nonneg_left h1 hK)
  have h3 := (h.norm_covariantDeriv_le p hp (l * I, I)).trans (mul_le_mul_of_nonneg_left h1' hK)
  set D₁ := covariantDeriv A w p (l, 1)
  set D₂ := covariantDeriv A w p (l * I, I)
  have h7 : |(conj D₁ * D₂).im| ≤ K ^ 2 * (L + 1) ^ 2 := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_conj, ← mul_pow, sq]
    exact mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  have h8 : |connectionCurvature A p (l, 1) (l * I, I)| ≤ (10 * κ + 70) * (L + 1) ^ 2 := by
    obtain ⟨τ, -, -, hτ⟩ := exists_twoForm isOpen_ball h.contDiffOn_form
    have h9 := (h.isNearlyPositive hp (hτ p hp)).norm_le
    have h10 := (abs_le.1 (h.abs_trace_le p hp)).1
    have h11 : 0 ≤ κ * ‖w p‖ ^ 2 := by positivity
    rw [hτ p hp, hτ p hp] at h9
    rw [← abs_neg, ← hτ p hp, sq]
    refine ((τ p).le_opNorm _).trans ?_
    rw [Fin.prod_univ_two]
    exact mul_le_mul (by linarith) (mul_le_mul h1 h1' (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  rw [two_pi_mul_windingForm isOpen_ball h.contDiffOn h.contDiffOn_form hp]
  set t := 8 * ‖w p‖ ^ 2 - 5
  have h9 : |16 * deriv Real.smoothTransition t| ≤ 32 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.deriv_smoothTransition_nonneg t))]
    linarith [Real.deriv_smoothTransition_le_two t]
  have h10 : |1 - Real.smoothTransition t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (16 * _), abs_mul (1 - _)]
  have h11 := mul_le_mul h9 h7 (abs_nonneg _) (by norm_num)
  have h12 := mul_le_mul h10 h8 (abs_nonneg _) zero_le_one
  linarith

include hκ hδ hR h hl in
/-- **The two-form of the zeros** on complex lines tends to that of the vortex. -/
theorem tendsto_integral_windingForm {P : ℂ[X]} {u : ℂ → ℂ} (hP : P ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hv : ∀ B, TendstoUniformlyOn (fun n z => ‖w n (l n * z, z)‖)
      (fun z => ‖P.eval z * exp (u z)‖) atTop (closedBall 0 B)) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hc : HasCompactSupport X) :
    Tendsto (fun n => ∫ z, (2 * Real.pi *
      windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℝ) * X z) atTop
        (𝓝 (4 * ∫ z, wirtingerBar (wirtinger (windingPotential P u)) z * X z)) := by
  obtain ⟨B, hB⟩ := hc.isCompact.isBounded.subset_ball 0
  let g (j : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (j * ‖P.eval z‖ ^ 2 - 1)
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((P.differentiable.contDiff.restrict_scalars ℝ).norm_sq ℝ)).sub
      contDiff_const)
  have hg1 (j : ℕ) (z : ℂ) : |1 - g j z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (j * ‖P.eval z‖ ^ 2 - 1),
      Real.smoothTransition.le_one (j * ‖P.eval z‖ ^ 2 - 1)]
  have h1 : ∀ᵐ z, ∀ᶠ j in atTop, g j z = 1 := by
    have h2 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz
    have h3 : 0 < ‖P.eval z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h3).eventually_ge_atTop 2]
      with j hj
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hgX (j : ℕ) : ContDiff ℝ ∞ fun z => g j z * X z := (ofRealCLM.contDiff.comp (hg j)).mul hX
  have hgX1 (j : ℕ) : Continuous fun z => ((1 - g j z : ℝ) : ℂ) * X z :=
    (continuous_ofReal.comp (continuous_const.sub (hg j).continuous)).mul hX.continuous
  have hgc (j : ℕ) : HasCompactSupport fun z => g j z * X z := hc.mul_left
  have hgs (j : ℕ) (z : ℂ) (hz : z ∈ tsupport fun z => g j z * X z) : P.eval z ≠ 0 := fun h0 => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    have h2 : ContinuousAt (fun y => j * ‖P.eval y‖ ^ 2 - 1) z := by fun_prop
    filter_upwards [h2.eventually_lt_const (u := 0) (by simp [h0])] with y hy
    simp only [g, Real.smoothTransition.zero_of_nonpos hy.le, ofReal_zero, zero_mul, Pi.zero_apply]
  set D := wirtingerBar (wirtinger (windingPotential P u)) with hD
  have hDc : Continuous D :=
    (contDiff_wirtinger (contDiff_wirtinger (contDiff_windingPotential hu)).1).2.continuous
  set T : ℕ → ℂ → ℝ := fun n z =>
    2 * Real.pi * windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] with hT
  -- the cut-off functions change little
  have h2 : Tendsto (fun j => ∫ z, ‖((1 - g j z : ℝ) : ℂ) * X z‖) atTop (𝓝 0) := by
    have h3 := tendsto_integral_of_dominated_convergence (μ := volume) (f := fun _ : ℂ => (0 : ℝ))
      (F := fun j z => ‖((1 - g j z : ℝ) : ℂ) * X z‖) (fun z => ‖X z‖) (fun j => ?_)
      (hX.continuous.integrable_of_hasCompactSupport hc).norm (fun j => .of_forall fun z => ?_) ?_
    · rwa [integral_zero] at h3
    · exact (hgX1 j).norm.aestronglyMeasurable
    · rw [norm_norm, norm_mul, norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 j z)
    · filter_upwards [h1] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun j hj => by simp [hj])
  have h3 : Tendsto (fun j => 4 * ∫ z, D z * (g j z * X z)) atTop (𝓝 (4 * ∫ z, D z * X z)) := by
    refine (tendsto_integral_of_dominated_convergence (fun z => ‖D z * X z‖) (fun j =>
      (hDc.mul (hgX j).continuous).aestronglyMeasurable) ((hDc.mul
        hX.continuous).integrable_of_hasCompactSupport hc.mul_left).norm (fun j =>
          .of_forall fun z => ?_) ?_).const_mul 4
    · change ‖D z * (g j z * X z)‖ ≤ _
      rw [mul_left_comm, norm_mul, norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [h1] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun j hj => by simp [hj])
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto (p := atTop)
    (F := fun (j n : ℕ) => ∫ z, T n z * (g j z * X z)) ?_ (.of_forall fun j =>
      tendsto_integral_windingForm_of_ne hδ hR h hl hP hu hv (hgX j) (hgc j) (hgs j)) h3
  refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
  have hL : 0 ≤ L := (norm_nonneg _).trans (hl 0)
  have hC : 0 < (32 * K ^ 2 + 10 * κ + 70) * (L + 1) ^ 2 := by positivity
  filter_upwards [(h2.eventually_lt_const (div_pos hε hC)).prod_mk
    ((hR.eventually_ge_atTop ((L + 1) * B)).and (hδ.eventually_lt_const one_pos))] with q hq
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hO : IsOpen {z | (l q.2 * z, z) ∈ ball 0 (R q.2)} := isOpen_line isOpen_ball _
  have h4 : tsupport X ⊆ {z | (l q.2 * z, z) ∈ ball 0 (R q.2)} := fun z hz =>
    mem_ball_line (hl q.2) hq2 (hB hz)
  have h5 : ContinuousOn (fun z => (T q.2 z : ℂ)) {z | (l q.2 * z, z) ∈ ball 0 (R q.2)} := by
    refine continuous_ofReal.comp_continuousOn (ContinuousOn.congr (f := fun z =>
      2 * (wirtinger (lineForm (w q.2) (A q.2) (l q.2)) z).im) ?_ fun z hz =>
        two_pi_mul_windingForm_line isOpen_ball (h q.2).contDiffOn (h q.2).contDiffOn_form hz)
    exact continuousOn_const.mul (continuous_im.comp_continuousOn (contDiffOn_wirtinger hO
      (contDiffOn_lineForm isOpen_ball (h q.2).contDiffOn (h q.2).contDiffOn_form
        (l q.2))).1.continuousOn)
  have h6 := integrable_mul_of_tsupport_subset hO h5 hX.continuous hc h4
  have h7 := integrable_mul_of_tsupport_subset hO h5 (hgX q.1).continuous (hgc q.1)
    ((tsupport_mul_subset_right).trans h4)
  rw [dist_eq_norm, ← integral_sub h6 h7]
  refine (norm_integral_le_of_norm_le (g := fun z => (32 * K ^ 2 + 10 * κ + 70) * (L + 1) ^ 2 *
    ‖((1 - g q.1 z : ℝ) : ℂ) * X z‖) ?_ (.of_forall fun z => ?_)).trans_lt ?_
  · exact ((hgX1 q.1).integrable_of_hasCompactSupport hc.mul_left).norm.const_mul _
  · by_cases hz : z ∈ tsupport X
    · rw [show (T q.2 z : ℂ) * X z - T q.2 z * (g q.1 z * X z) =
        T q.2 z * (((1 - g q.1 z : ℝ) : ℂ) * X z) by push_cast; ring, norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_right (abs_windingForm_le (h q.2) hκ hq3.le (h4 hz) (hl q.2))
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [integral_const_mul, mul_comm]
    exact (lt_div_iff₀ hC).1 hq1

include hκ hδ hR h hl in
/-- **The moments of the two-form of the zeros** on complex lines tend to the power sums of the
zeros of the vortex. -/
theorem exists_tendsto_moment {q : ℂ → ℂ} {P : ℂ[X]} {u : ℂ → ℂ} (hP : P ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hα : IsVortex κ q fun z => P.eval z * exp (u z))
    {θ : ℕ → ℂ × ℂ → ℝ}
    (hθ : ∀ B, TendstoUniformlyOn (fun n p => exp (θ n p * I) * w n p)
      (fun p => P.eval p.2 * exp (u p.2)) atTop (closedBall 0 B)) :
    ∃ B₀, ∀ B, B₀ ≤ B → ∀ k : ℕ, Tendsto (fun n => ∫ z in ball (0 : ℂ) B,
      (windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℂ) * z ^ k) atTop
        (𝓝 (P.roots.map (· ^ k)).sum) := by
  set α : ℂ → ℂ := fun z => P.eval z * exp (u z) with hαdef
  obtain ⟨r, hr, hrα⟩ : ∃ r, 0 < r ∧ ∀ z, r ≤ ‖z‖ → 7 / 8 ≤ ‖α z‖ ^ 2 := by
    obtain ⟨c, hc, -, h1⟩ := hα.exists_decay hκ
    obtain ⟨C, hC⟩ := h1 0
    have h2 : Tendsto (fun x => C * Real.exp (-c * x)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun x => -c * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul C
    obtain ⟨r, hr⟩ := eventually_atTop.1 (h2.eventually_le_const (u := 1 / 8) (by norm_num))
    refine ⟨max r 1, by positivity, fun z hz => ?_⟩
    have h3 := (hC z).trans (hr _ ((le_max_left _ _).trans hz))
    rw [norm_iteratedFDeriv_zero] at h3
    linarith [le_of_abs_le h3]
  have hv (B : ℝ) : TendstoUniformlyOn (fun n z => ‖w n (l n * z, z)‖) (fun z => ‖α z‖) atTop
      (closedBall 0 B) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hθ ((L + 1) * B)) ε hε] with n hn z hz
    have h0 : 0 < L + 1 := by linarith [(norm_nonneg _).trans (hl n)]
    have h1 := hn (l n * z, z) (mem_closedBall_zero_iff.2 ((norm_line_le (hl n) z).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) h0.le)))
    refine lt_of_le_of_lt ?_ h1
    rw [dist_eq_norm, dist_eq_norm]
    have h2 := abs_norm_sub_norm_le (α z) (exp (θ n (l n * z, z) * I) * w n (l n * z, z))
    rwa [norm_mul (exp _), norm_exp_ofReal_mul_I, one_mul] at h2
  refine ⟨2 * r, fun B hB k => ?_⟩
  set Y : ℂ → ℂ := fun z => (discCutoff r z : ℂ) * z ^ k with hYdef
  have hχ : ContDiff ℝ ∞ fun z => (discCutoff r z : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_discCutoff r)
  have hY : ContDiff ℝ ∞ Y := hχ.mul (contDiff_id.pow k)
  have hYc : HasCompactSupport Y := (hasCompactSupport_discCutoff hr).mul_right
  have h1 := tendsto_integral_windingForm hκ hδ hR h hl hP hu hv hY hYc
  have hY0 (z : ℂ) (hz : ‖z‖ < 5 / 4 * r) : Y =ᶠ[𝓝 z] fun z => z ^ k := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    simp only [hYdef, discCutoff_eq_one hr hy.le, ofReal_one, one_mul]
  have hY1 (z : ℂ) (hz : ‖z‖ < 5 / 4 * r) : wirtingerBar Y z = 0 := by
    rw [(wirtinger_congr (hY0 z hz)).2]
    exact (wirtinger_of_differentiableAt (differentiable_pow k z)).2
  have hroot {a : ℂ} (ha : P.eval a = 0) : ‖a‖ < r := by
    by_contra! h2
    have h3 := hrα a h2
    rw [hαdef] at h3
    norm_num [ha] at h3
  -- the integral for the vortex
  have h2 : 4 * ∫ z, wirtingerBar (wirtinger (windingPotential P u)) z * Y z =
      ((2 * Real.pi : ℝ) : ℂ) * (P.roots.map (· ^ k)).sum := by
    have e1 := (integral_mul_wirtinger isOpen_univ (contDiff_wirtinger
      (contDiff_windingPotential (P := P) hu)).1.contDiffOn hY hYc (subset_univ _)).2
    have e2 : ∫ z, wirtinger (windingPotential P u) z * wirtingerBar Y z =
        ∫ z, P.derivative.eval z / P.eval z * wirtingerBar Y z / 2 := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      rcases lt_or_ge ‖z‖ (5 / 4 * r) with hz | hz
      · simp only [hY1 z hz, mul_zero, zero_div]
      · have e3 : windingPotential P u =ᶠ[𝓝 z] fun y => (Real.log ‖P.eval y‖ : ℂ) := by
          filter_upwards [continuous_norm.continuousAt.eventually
            (lt_mem_nhds (show r < ‖z‖ by linarith))] with y hy
          have e4 := cutLog_sub_eq (u := u) fun h => (hroot h).not_gt hy
          rw [cutLog_eq_log (by linarith [hrα y hy.le]), Real.log_pow, Nat.cast_ofNat, sub_self,
            ofReal_zero] at e4
          linear_combination -e4 / 2
        have e5 : P.eval z ≠ 0 := fun h => by linarith [hroot h]
        beta_reduce
        rw [(wirtinger_congr e3).1, wirtinger_log_norm_eval e5]
        ring
    have e3 : (P.roots.map Y).sum = (P.roots.map (· ^ k)).sum := by
      refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      have e4 := hroot ((Polynomial.mem_roots hP).1 ha)
      exact (hY0 a (by linarith)).self_of_nhds
    rw [e2, integral_div, integral_derivative_div_mul hP hY hYc fun z hz => ?_, e3] at e1
    · push_cast
      linear_combination 4 * e1
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_
      have e4 := hroot hz
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖z‖ < 5 / 4 * r by linarith))] with y hy using hY1 y hy
  -- the moments
  have h3 : ∀ᶠ n in atTop, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ z, (2 * Real.pi *
      windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℝ) * Y z) =
        ∫ z in ball (0 : ℂ) B,
          (windingForm (w n) (A n) (l n * z, z) ![(l n, 1), (l n * I, I)] : ℂ) * z ^ k := by
    filter_upwards [hR.eventually_ge_atTop ((L + 1) * B),
      Metric.tendstoUniformlyOn_iff.1 (hv B) (1 / 50) (by norm_num)] with n hn hn'
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 B)]
    · refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have e1 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      rcases lt_or_ge ‖z‖ (5 / 4 * r) with hz' | hz'
      · have e2 : Y z = z ^ k := (hY0 z hz').self_of_nhds
        rw [e2, ofReal_mul (2 * Real.pi), mul_assoc _ _ (z ^ k), inv_mul_cancel_left₀ e1]
      · have e2 := (abs_lt.1 (hn' z (ball_subset_closedBall hz))).2
        have e3 := hrα z (by linarith)
        have e4 : 9 / 10 ≤ ‖α z‖ := by nlinarith [norm_nonneg (α z)]
        replace e4 : 3 / 4 ≤ ‖w n (l n * z, z)‖ ^ 2 := by nlinarith
        have e5 := windingForm_eq_zero isOpen_ball (h n).contDiffOn (h n).contDiffOn_form
          (mem_ball_line (hl n) hn hz) e4
        simp [e5]
    · intro z hz
      have e1 : 7 / 4 * r ≤ ‖z‖ := by
        have e2 : B ≤ ‖z‖ := by simpa using hz
        linarith
      simp [hYdef, discCutoff_eq_zero hr e1]
  have h4 := (h1.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹).congr' h3
  rwa [h2, inv_mul_cancel_left₀ (ofReal_ne_zero.2 (by positivity))] at h4

end Sequence

end SeibergWitten.VortexPosition

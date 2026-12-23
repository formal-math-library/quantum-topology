/-
Functions with bounded derivatives in the mean have subsequences that converge in the mean.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compactness in the mean

Functions on a ball whose derivatives are bounded in the mean are close in the mean to their
averages over small balls. If they converge weakly the averages converge, so the functions are a
Cauchy sequence in the mean on smaller balls, and a subsequence converges almost everywhere.

## Main results

* `MeasureTheory.tendsto_lintegral_enorm_sub`: these sequences are Cauchy in the mean.
* `MeasureTheory.exists_subseq_ae_tendsto`: countably many such sequences have one subsequence that
  converges almost everywhere.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The mean of the difference of two translates is bounded by that of the derivative. -/
theorem lintegral_enorm_comp_add_sub_le {g : E → F} {r R : ℝ} {y : E}
    (hg : ContDiffOn ℝ 1 g (ball 0 R)) (hy : r + ‖y‖ ≤ R) :
    ∫⁻ x in ball 0 r, ‖g (x + y) - g x‖ₑ ∂μ ≤ ‖y‖ₑ * ∫⁻ x in ball 0 R, ‖fderiv ℝ g x‖ₑ ∂μ := by
  have hmem {x : E} (hx : x ∈ ball 0 r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      x + s • y ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hx ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    have := mul_le_of_le_one_left (norm_nonneg y) hs.2
    linarith
  have hH : Measurable ((ball 0 R).indicator fun x => ‖fderiv ℝ g x‖ₑ) :=
    (measurable_fderiv ℝ g).enorm.indicator measurableSet_ball
  have key (x) (hx : x ∈ ball 0 r) : ‖g (x + y) - g x‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1,
        ‖y‖ₑ * (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ) (x + s • y) := by
    have hd (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s => g (x + s • y)) (fderiv ℝ g (x + s • y) y) s := by
      rw [uIcc_of_le zero_le_one] at hs
      have h₁ : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact ((hg.contDiffAt (isOpen_ball.mem_nhds (hmem hx hs))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s h₁
    have hc : ContinuousOn (fun s : ℝ => fderiv ℝ g (x + s • y) y) (uIcc 0 1) := by
      refine ((hg.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp (by fun_prop)
        fun s hs => ?_).clm_apply continuousOn_const
      rw [uIcc_of_le zero_le_one] at hs
      exact hmem hx hs
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    simp only [one_smul, zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one] at h
    rw [← h]
    refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioc
      fun s hs => ?_)
    rw [indicator_of_mem (hmem hx (Ioc_subset_Icc_self hs)), mul_comm]
    exact (fderiv ℝ g (x + s • y)).le_opENorm y
  have hHm : Measurable fun p : E × ℝ => (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ)
      (p.1 + p.2 • y) := hH.comp (by fun_prop)
  have hHs (s : ℝ) : Measurable fun x : E => (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ)
      (x + s • y) := hH.comp (measurable_add_const _)
  calc _ ≤ ∫⁻ x in ball 0 r, (∫⁻ s in Ioc (0 : ℝ) 1,
        ‖y‖ₑ * (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ) (x + s • y)) ∂μ :=
        setLIntegral_mono' measurableSet_ball key
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ x in ball 0 r,
        ‖y‖ₑ * (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ) (x + s • y) ∂μ) :=
        lintegral_lintegral_swap (hHm.const_mul _).aemeasurable
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (‖y‖ₑ * ∫⁻ x in ball 0 R, ‖fderiv ℝ g x‖ₑ ∂μ) := by
        refine lintegral_mono fun s => ?_
        rw [lintegral_const_mul _ (hHs s)]
        gcongr ‖y‖ₑ * ?_
        refine (setLIntegral_le_lintegral _ _).trans_eq ?_
        rw [lintegral_add_right_eq_self fun x => (ball 0 R).indicator (fun x => ‖fderiv ℝ g x‖ₑ) x,
          lintegral_indicator measurableSet_ball]
    _ = _ := by simp

/-- Functions with bounded derivatives in the mean that converge weakly converge in the mean. -/
theorem tendsto_lintegral_enorm_sub {g : ℕ → E → ℂ} {r R : ℝ} (hr : r < R) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hg : ∀ n, ContDiffOn ℝ 1 (g n) (ball 0 R)) (h₀ : ∀ n, ∫⁻ x in ball 0 R, ‖g n x‖ₑ ∂μ ≤ C)
    (hd : ∀ n, ∫⁻ x in ball 0 R, ‖fderiv ℝ (g n) x‖ₑ ∂μ ≤ C)
    (hw : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 R →
      ∃ l, Tendsto (fun n => ∫ x in ball 0 R, f x • g n x ∂μ) atTop (𝓝 l)) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ x in ball 0 r, ‖g p.1 x - g p.2 x‖ₑ ∂μ) atTop (𝓝 0) := by
  -- the functions on the whole space
  let G (p : ℕ × ℕ) : E → ℂ := (ball 0 R).indicator fun x => g p.1 x - g p.2 x
  have hGm (p) : Measurable (G p) := by
    classical
    change Measurable ((ball 0 R).indicator fun x => g p.1 x - g p.2 x)
    rw [← piecewise_eq_indicator]
    exact ((hg _).continuousOn.sub (hg _).continuousOn).measurable_piecewise continuousOn_const
      measurableSet_ball
  have hGl (p) : ∫⁻ x, ‖G p x‖ₑ ∂μ ≤ 2 * C := by
    have e (x : E) : ‖G p x‖ₑ = (ball 0 R).indicator (fun x => ‖g p.1 x - g p.2 x‖ₑ) x :=
      enorm_indicator_eq_indicator_enorm _ _
    simp only [e]
    rw [lintegral_indicator measurableSet_ball]
    refine (lintegral_mono fun x => enorm_sub_le).trans ?_
    rw [lintegral_add_left' ((hg _).continuousOn.aestronglyMeasurable measurableSet_ball).enorm,
      two_mul]
    exact add_le_add (h₀ _) (h₀ _)
  have hGi (p) : Integrable (G p) μ :=
    ⟨(hGm p).aestronglyMeasurable, (hGl p).trans_lt (by finiteness)⟩
  -- the main estimate
  have key (ρ : ContDiffBump (0 : E)) (hρ : r + ρ.rOut ≤ R) (p : ℕ × ℕ) :
      ∫⁻ x in ball 0 r, ‖g p.1 x - g p.2 x‖ₑ ∂μ ≤ ENNReal.ofReal ρ.rOut * (2 * C) +
        ∫⁻ x in ball 0 r, ‖∫ w, ρ.normed μ (w - x) • G p w ∂μ‖ₑ ∂μ := by
    have hrR : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hr.le
    have hG {x : E} (hx : x ∈ ball 0 R) : G p x = g p.1 x - g p.2 x := indicator_of_mem hx _
    have h₁ (x : E) (hx : x ∈ ball 0 r) : ‖g p.1 x - g p.2 x‖ₑ ≤
        ∫⁻ y, ‖ρ.normed μ y‖ₑ * ‖G p (x + y) - G p x‖ₑ ∂μ +
          ‖∫ w, ρ.normed μ (w - x) • G p w ∂μ‖ₑ := by
      have i₁ : Integrable (fun y => ρ.normed μ y • G p (x + y)) μ := by
        refine ((hGi p).comp_add_left x).bdd_smul (1 / μ.real (closedBall 0 ρ.rIn))
          ρ.continuous_normed.aestronglyMeasurable (.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (ρ.nonneg_normed _)]
        exact ρ.normed_le_div_measure_closedBall_rIn μ _
      have i₂ : Integrable (fun y => ρ.normed μ y • G p x) μ := ρ.integrable_normed.smul_const _
      have e : G p x = ∫ w, ρ.normed μ (w - x) • G p w ∂μ -
          ∫ y, ρ.normed μ y • (G p (x + y) - G p x) ∂μ := by
        rw [← integral_add_left_eq_self _ x]
        simp only [add_sub_cancel_left, smul_sub]
        rw [integral_sub i₁ i₂, sub_sub_cancel, integral_smul_const, ρ.integral_normed, one_smul]
      rw [← hG (hrR hx), e, add_comm]
      refine enorm_sub_le.trans (add_le_add_right ?_ _)
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      simp only [enorm_smul, ← e]
    have h₂ (y : E) : ‖ρ.normed μ y‖ₑ * ∫⁻ x in ball 0 r, ‖G p (x + y) - G p x‖ₑ ∂μ ≤
        ‖ρ.normed μ y‖ₑ * (ENNReal.ofReal ρ.rOut * (2 * C)) := by
      by_cases hy : y ∈ ball 0 ρ.rOut
      · gcongr ‖ρ.normed μ y‖ₑ * ?_
        have hy' : ‖y‖ < ρ.rOut := mem_ball_zero_iff.1 hy
        have hxy {x : E} (hx : x ∈ ball 0 r) : x + y ∈ ball 0 R := by
          rw [mem_ball_zero_iff] at hx ⊢
          linarith [norm_add_le x y]
        have hn (n : ℕ) := (lintegral_enorm_comp_add_sub_le (μ := μ) (hg n) (by linarith :
          r + ‖y‖ ≤ R)).trans (mul_le_mul_right (hd n) _)
        have hy₁ : ‖y‖ₑ ≤ ENNReal.ofReal ρ.rOut := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hy'.le
        have hme : AEMeasurable (fun x => ‖g p.1 (x + y) - g p.1 x‖ₑ) (μ.restrict (ball 0 r)) :=
          ((((hg p.1).continuousOn.comp (by fun_prop) fun x hx => hxy hx).sub
            ((hg p.1).continuousOn.mono hrR)).aestronglyMeasurable measurableSet_ball).enorm
        calc _ ≤ ∫⁻ x in ball 0 r,
                (‖g p.1 (x + y) - g p.1 x‖ₑ + ‖g p.2 (x + y) - g p.2 x‖ₑ) ∂μ := by
              refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
              rw [hG (hxy hx), hG (hrR hx), sub_sub_sub_comm]
              exact enorm_sub_le
          _ ≤ ‖y‖ₑ * C + ‖y‖ₑ * C := by
              rw [lintegral_add_left' hme]
              exact add_le_add (hn _) (hn _)
          _ = ‖y‖ₑ * (2 * C) := by rw [two_mul, mul_add]
          _ ≤ _ := by gcongr
      · have : ρ.normed μ y = 0 := by
          rw [← Function.notMem_support, ρ.support_normed_eq]
          exact hy
        simp [this]
    have hm : Measurable fun q : E × E => ‖ρ.normed μ q.2‖ₑ * ‖G p (q.1 + q.2) - G p q.1‖ₑ :=
      (ρ.continuous_normed.measurable.comp measurable_snd).enorm.mul
        (((hGm p).comp (measurable_fst.add measurable_snd)).sub ((hGm p).comp measurable_fst)).enorm
    have h₃ : ∫⁻ y, ‖ρ.normed μ y‖ₑ ∂μ = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm ρ.integrable_normed]
      simp only [Real.norm_of_nonneg (ρ.nonneg_normed _), ρ.integral_normed, ENNReal.ofReal_one]
    calc _ ≤ ∫⁻ x in ball 0 r, (∫⁻ y, ‖ρ.normed μ y‖ₑ * ‖G p (x + y) - G p x‖ₑ ∂μ +
          ‖∫ w, ρ.normed μ (w - x) • G p w ∂μ‖ₑ) ∂μ := setLIntegral_mono' measurableSet_ball h₁
      _ = ∫⁻ x in ball 0 r, ∫⁻ y, ‖ρ.normed μ y‖ₑ * ‖G p (x + y) - G p x‖ₑ ∂μ ∂μ +
          ∫⁻ x in ball 0 r, ‖∫ w, ρ.normed μ (w - x) • G p w ∂μ‖ₑ ∂μ :=
          lintegral_add_left hm.lintegral_prod_right' _
      _ ≤ _ := by
          gcongr
          rw [lintegral_lintegral_swap hm.aemeasurable]
          calc _ = ∫⁻ y, ‖ρ.normed μ y‖ₑ * ∫⁻ x in ball 0 r, ‖G p (x + y) - G p x‖ₑ ∂μ ∂μ :=
                lintegral_congr fun y => lintegral_const_mul _ (((hGm p).comp
                  (measurable_add_const y)).sub (hGm p)).enorm
            _ ≤ _ := (lintegral_mono h₂).trans_eq (by
              rw [lintegral_mul_const _ ρ.continuous_normed.measurable.enorm, h₃, one_mul])
  have conv (ρ : ContDiffBump (0 : E)) (hρ : r + ρ.rOut < R) : Tendsto (fun p =>
      ∫⁻ x in ball 0 r, ‖∫ w, ρ.normed μ (w - x) • G p w ∂μ‖ₑ ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (α := E) (μ := μ.restrict (ball 0 r))]
    have hb (x : E) : ‖ρ.normed μ x‖ₑ ≤ ENNReal.ofReal (1 / μ.real (closedBall 0 ρ.rIn)) := by
      rw [Real.enorm_of_nonneg (ρ.nonneg_normed x)]
      exact ENNReal.ofReal_le_ofReal (ρ.normed_le_div_measure_closedBall_rIn μ x)
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ => ENNReal.ofReal (1 / μ.real (closedBall 0 ρ.rIn)) * (2 * C)) (.of_forall fun p => ?_)
      (.of_forall fun p => .of_forall fun x => ?_) ?_ ?_
    · exact (StronglyMeasurable.integral_prod_right (f := fun x w => ρ.normed μ (w - x) • G p w)
        ((ρ.continuous_normed.measurable.comp (measurable_snd.sub measurable_fst)).smul
          ((hGm p).comp measurable_snd)).stronglyMeasurable).measurable.enorm
    · refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [enorm_smul]
      refine (lintegral_mono fun w => mul_le_mul_left (hb (w - x)) _).trans ?_
      rw [lintegral_const_mul _ (hGm p).enorm]
      gcongr
      exact hGl p
    · rw [setLIntegral_const]
      finiteness
    · refine (ae_restrict_mem measurableSet_ball).mono fun x hx => ?_
      have hsub : tsupport (fun w => ρ.normed μ (w - x)) ⊆ closedBall x ρ.rOut := by
        refine closure_minimal (fun w hw => ?_) isClosed_closedBall
        have : w - x ∈ Function.support (ρ.normed μ) := hw
        rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at this
        exact this.le
      have hcont : Continuous fun w => ρ.normed μ (w - x) :=
        ρ.continuous_normed.comp (continuous_id.sub continuous_const)
      have hsub' : closedBall x ρ.rOut ⊆ ball 0 R :=
        closedBall_subset_ball' (by linarith [mem_ball.1 hx])
      obtain ⟨l, hl⟩ := hw (fun w => ρ.normed μ (w - x)) hcont
        ((isCompact_closedBall x ρ.rOut).of_isClosed_subset (isClosed_tsupport _) hsub)
        (hsub.trans hsub')
      have h := (hl.comp tendsto_fst).sub (hl.comp tendsto_snd)
      rw [prod_atTop_atTop_eq, sub_self] at h
      have h' := (continuous_enorm.tendsto (0 : ℂ)).comp h
      rw [enorm_zero] at h'
      refine h'.congr fun p => congrArg _ ?_
      have hi (n : ℕ) :
          Integrable (fun w => ρ.normed μ (w - x) • g n w) (μ.restrict (ball 0 R)) := by
        refine Integrable.bdd_smul ⟨(hg n).continuousOn.aestronglyMeasurable measurableSet_ball,
          (h₀ n).trans_lt hC.lt_top⟩ (1 / μ.real (closedBall 0 ρ.rIn))
            hcont.aestronglyMeasurable (.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (ρ.nonneg_normed _)]
        exact ρ.normed_le_div_measure_closedBall_rIn μ _
      have e (w : E) : ρ.normed μ (w - x) • G p w = (ball 0 R).indicator (fun w =>
          ρ.normed μ (w - x) • g p.1 w - ρ.normed μ (w - x) • g p.2 w) w := by
        by_cases hw : w ∈ ball 0 R
        · simp only [G, indicator_of_mem hw, smul_sub]
        · simp only [G, indicator_of_notMem hw, smul_zero]
      simp only [e]
      rw [integral_indicator measurableSet_ball, integral_sub (hi _) (hi _)]
      rfl
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * (2 * C) ≤ ε / 2 := by
    have h : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * (2 * C)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).mono_left
        nhdsWithin_le_nhds) (Or.inr (by finiteness : 2 * C ≠ ∞))
    exact (eventually_mem_nhdsWithin.and
      (ENNReal.tendsto_nhds_zero.1 h (ε / 2) (ENNReal.half_pos hε.ne'))).exists
  let ρ : ContDiffBump (0 : E) := ⟨min δ ((R - r) / 2) / 2, min δ ((R - r) / 2),
    half_pos (lt_min hδ (by linarith)), half_lt_self (lt_min hδ (by linarith))⟩
  have hρ : r + ρ.rOut < R := by
    change r + min δ ((R - r) / 2) < R
    linarith [min_le_right δ ((R - r) / 2)]
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (conv ρ hρ) (ε / 2) (ENNReal.half_pos hε.ne')]
    with p hp
  refine (key ρ hρ.le p).trans ((add_le_add ?_ hp).trans_eq (ENNReal.add_halves ε))
  refine le_trans ?_ hδε
  gcongr
  exact min_le_left _ _

/-- Countably many sequences that are Cauchy in the mean have one subsequence along which all
converge almost everywhere. -/
theorem exists_subseq_ae_tendsto {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [CompleteSpace F] {μ : ℕ → Measure α} {f : ℕ → ℕ → α → F}
    (hm : ∀ k n, AEStronglyMeasurable (f k n) (μ k))
    (h : ∀ k, Tendsto (fun p : ℕ × ℕ => ∫⁻ x, ‖f k p.1 x - f k p.2 x‖ₑ ∂μ k) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∀ᵐ x ∂μ k,
      ∃ l, Tendsto (fun n => f k (φ n) x) atTop (𝓝 l) := by
  have h₁ (n : ℕ) : ∀ᶠ N in atTop, ∀ k ≤ n, ∀ m ≥ N,
      ∫⁻ x, ‖f k m x - f k N x‖ₑ ∂μ k ≤ 2⁻¹ ^ n := by
    refine (eventually_all_finite (finite_Iic n)).2 fun k _ => ?_
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h k) (2⁻¹ ^ n)
      (ENNReal.pow_pos (by simp) n))
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b] with N ha hb m hm
    exact hab (m, N) ⟨ha.trans hm, hb⟩
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually h₁
  refine ⟨φ, hφ, fun k => ?_⟩
  have hm' (n : ℕ) : AEMeasurable (fun x => ‖f k (φ (n + 1 + k)) x - f k (φ (n + k)) x‖ₑ) (μ k) :=
    ((hm k _).sub (hm k _)).enorm
  have h₂ : ∫⁻ x, ∑' n, ‖f k (φ (n + 1 + k)) x - f k (φ (n + k)) x‖ₑ ∂μ k ≠ ∞ := by
    rw [lintegral_tsum hm']
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) (by simp) (ENNReal.tsum_le_tsum
      fun n => (hφ' (n + k) k (by omega) _ (hφ.monotone (by omega))).trans ?_)
    exact pow_le_pow_right_of_le_one' (by simp) (by omega)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm') h₂] with x hx
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top
    (f := fun n => f k (φ (n + k)) x) _ (fun n => by
      rw [edist_comm, edist_eq_enorm_sub]) hx.ne)
  exact ⟨l, (tendsto_add_atTop_iff_nat k).1 hl⟩

/-- A sequence that is Cauchy in the mean converges in the mean to its limit almost everywhere. -/
theorem tendsto_lintegral_enorm_sub_of_ae_tendsto {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : ℕ → α → F} {l : α → F}
    (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun p : ℕ × ℕ => ∫⁻ x, ‖f p.1 x - f p.2 x‖ₑ ∂μ) atTop (𝓝 0))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (l x))) :
    Tendsto (fun n => ∫⁻ x, ‖f n x - l x‖ₑ ∂μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h ε hε)
  filter_upwards [eventually_ge_atTop a] with n hn
  have h₁ : ∫⁻ x, ‖f n x - l x‖ₑ ∂μ ≤ ∫⁻ x, liminf (fun m => ‖f n x - f m x‖ₑ) atTop ∂μ := by
    refine lintegral_mono_ae (hl.mono fun x hx => ?_)
    exact ((continuous_enorm.tendsto _).comp (hx.const_sub (f n x))).liminf_eq.ge
  refine h₁.trans ((lintegral_liminf_le' fun m => ((hm n).sub (hm m)).enorm).trans ?_)
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop b] with m hm using hab (n, m) ⟨hn, hm⟩

end MeasureTheory

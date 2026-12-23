/-
An increasing function of the line with given germs at zero and one.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Port.Manifold.PlaneCurves.HalfPlaneChart

/-!
# Changes of parameter with given germs at both ends

Two increasing germs, at zero with value zero and at one with value one, are the ends of one
increasing diffeomorphism of the line.

## Main results

* `Sutured.exists_increasing_of_germs`
-/

open Set Filter Function MeasureTheory intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace Sutured

/-- An increasing diffeomorphism of the line that follows a given smooth function near zero and
near one, where this takes the values zero and one with positive derivatives. -/
theorem exists_increasing_of_germs {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h0U : (0 : ℝ) ∈ U)
    (h1U : (1 : ℝ) ∈ U) (hh : ContDiffOn ℝ ∞ h U) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hd0 : 0 < deriv h 0) (hd1 : 0 < deriv h 1) :
    ∃ H φ : ℝ → ℝ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ φ ∧ StrictMono H ∧ (∀ x, 0 < deriv φ x) ∧
      LeftInverse φ H ∧ RightInverse φ H ∧ H 0 = 0 ∧ H 1 = 1 ∧
      H =ᶠ[𝓝 0] h ∧ H =ᶠ[𝓝 1] h := by
  have hdc : ContinuousOn (deriv h) U := hh.continuousOn_deriv_of_isOpen hU (by simp)
  set B := max (deriv h 0) (deriv h 1) + 1 with hB
  have hBpos : 0 < B := by
    have := le_max_left (deriv h 0) (deriv h 1)
    linarith
  -- where the derivative is positive and bounded
  obtain ⟨δ, hδ, hδp⟩ : ∃ δ > 0, ∀ x, (|x| ≤ δ ∨ |x - 1| ≤ δ) →
      x ∈ U ∧ 0 < deriv h x ∧ deriv h x ≤ B := by
    have key : ∀ p, p ∈ U → 0 < deriv h p → deriv h p < B →
        ∀ᶠ x in 𝓝 p, x ∈ U ∧ 0 < deriv h x ∧ deriv h x ≤ B := fun p hp hp0 hpB => by
      have hc := hdc.continuousAt (hU.mem_nhds hp)
      filter_upwards [hU.mem_nhds hp, hc.eventually (lt_mem_nhds hp0),
        hc.eventually (gt_mem_nhds hpB)] with x hx hx0 hxB
      exact ⟨hx, hx0, hxB.le⟩
    obtain ⟨d₀, hd₀, hball₀⟩ := Metric.eventually_nhds_iff.1
      (key 0 h0U hd0 (by linarith [le_max_left (deriv h 0) (deriv h 1)]))
    obtain ⟨d₁, hd₁, hball₁⟩ := Metric.eventually_nhds_iff.1
      (key 1 h1U hd1 (by linarith [le_max_right (deriv h 0) (deriv h 1)]))
    refine ⟨min d₀ d₁ / 2, by positivity, fun x hx => ?_⟩
    rcases hx with hx | hx
    · refine hball₀ ?_
      rw [Real.dist_eq, sub_zero]
      linarith [min_le_left d₀ d₁]
    · refine hball₁ ?_
      rw [Real.dist_eq]
      linarith [min_le_right d₀ d₁]
  set ε := min (min δ (1 / 8)) (1 / (8 * B)) with hε
  have hεpos : 0 < ε := lt_min (lt_min hδ (by norm_num)) (by positivity)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεB : ε * B ≤ 1 / 8 := by
    have : ε * (8 * B) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    linarith
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hεpos, half_lt_self hεpos⟩
  let χ₁ : ContDiffBump (1 : ℝ) := ⟨ε / 2, ε, half_pos hεpos, half_lt_self hεpos⟩
  set χ : ℝ → ℝ := fun x => χ₀ x + χ₁ x with hχ
  have hsupp₀ : ∀ x, ε ≤ |x| → χ₀ x = 0 := fun x hx =>
    χ₀.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  have hsupp₁ : ∀ x, ε ≤ |x - 1| → χ₁ x = 0 := fun x hx =>
    χ₁.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  have hzero : ∀ x, ε ≤ |x| → ε ≤ |x - 1| → χ x = 0 := fun x hx hx' => by
    simp [hχ, hsupp₀ x hx, hsupp₁ x hx']
  have hχs : ContDiff ℝ ∞ χ := χ₀.contDiff.add χ₁.contDiff
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => by
    refine ⟨add_nonneg χ₀.nonneg χ₁.nonneg, ?_⟩
    show χ₀ x + χ₁ x ≤ 1
    rcases le_or_gt ε |x| with hx | hx
    · simpa [hsupp₀ x hx] using χ₁.le_one
    · have := abs_lt.1 hx
      rw [hsupp₁ x (by rw [abs_of_neg (by linarith)]; linarith), add_zero]
      exact χ₀.le_one
  have hpos : ∀ x, χ x ≠ 0 → x ∈ U ∧ 0 < deriv h x ∧ deriv h x ≤ B := fun x hx => by
    refine hδp x ?_
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hx (hzero x (hεδ.trans hcon.1.le) (hεδ.trans hcon.2.le))
  -- the weighted derivative
  set g : ℝ → ℝ := fun x => χ x * deriv h x with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hχs.contDiffAt.mul ((hh.deriv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hx))
    · have hx' : ε < |x| ∧ ε < |x - 1| :=
        ⟨not_le.1 fun h' => hx (hδp x (.inl (h'.trans hεδ))).1,
          not_le.1 fun h' => hx (hδp x (.inr (h'.trans hεδ))).1⟩
      refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [((isOpen_lt continuous_const continuous_abs).inter
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))))
          |>.mem_nhds hx'] with y hy
      simp [hg, hzero y hy.1.le hy.2.le]
  have hgle : ∀ x, g x ≤ χ x * B := fun x => by
    rcases eq_or_ne (χ x) 0 with h' | h'
    · simp [hg, h']
    · exact mul_le_mul_of_nonneg_left (hpos x h').2.2 (hχ01 x).1
  -- little weight in the unit interval
  have hweight : (∫ x in (0 : ℝ)..1, χ x) ≤ 2 * ε := by
    have hi : ∀ a b, IntervalIntegrable χ volume a b := fun a b =>
      hχs.continuous.intervalIntegrable a b
    rw [← integral_add_adjacent_intervals (hi 0 ε) (hi ε 1),
      ← integral_add_adjacent_intervals (hi ε (1 - ε)) (hi (1 - ε) 1)]
    have e1 : ∫ x in (0 : ℝ)..ε, χ x ≤ ε := by
      refine (integral_mono_on hεpos.le (hi _ _) _root_.intervalIntegrable_const
        fun x _ => (hχ01 x).2).trans ?_
      simp
    have e2 : ∫ x in ε..(1 - ε), χ x = 0 := by
      refine (integral_congr fun x hx => ?_).trans integral_zero
      rw [uIcc_of_le (by linarith)] at hx
      exact hzero x (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1)
        (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
    have e3 : ∫ x in (1 - ε)..1, χ x ≤ ε := by
      refine (integral_mono_on (by linarith) (hi _ _) _root_.intervalIntegrable_const
        fun x _ => (hχ01 x).2).trans ?_
      simp
    linarith
  have hint : (∫ x in (0 : ℝ)..1, g x) ≤ 1 / 4 := by
    calc (∫ x in (0 : ℝ)..1, g x) ≤ ∫ x in (0 : ℝ)..1, χ x * B :=
          integral_mono_on zero_le_one (hgs.continuous.intervalIntegrable _ _)
            ((hχs.continuous.mul continuous_const).intervalIntegrable _ _) fun x _ => hgle x
      _ ≤ 1 / 4 := by
          rw [intervalIntegral.integral_mul_const]
          nlinarith
  have hrest : 3 / 4 ≤ ∫ x in (0 : ℝ)..1, (1 - χ x) := by
    rw [integral_sub _root_.intervalIntegrable_const (hχs.continuous.intervalIntegrable _ _)]
    simp
    linarith
  set c := (1 - ∫ x in (0 : ℝ)..1, g x) / ∫ x in (0 : ℝ)..1, (1 - χ x) with hc
  have hcpos : 0 < c := div_pos (by linarith) (by linarith)
  set k : ℝ → ℝ := fun x => g x + c * (1 - χ x) with hk
  have hks : ContDiff ℝ ∞ k := hgs.add (contDiff_const.mul (contDiff_const.sub hχs))
  have hkpos : ∀ x, 0 < k x := fun x => by
    rcases eq_or_ne (χ x) 0 with h' | h'
    · simp [hk, hg, h', hcpos]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne (hχ01 x).1 h'.symm) (hpos x h').2.1)
        (mul_nonneg hcpos.le (sub_nonneg.2 (hχ01 x).2))
  set H : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, k t with hH
  have hHd : ∀ x, HasDerivAt H (k x) x := fun x =>
    integral_hasDerivAt_right (hks.continuous.intervalIntegrable 0 x)
      (hks.continuous.stronglyMeasurableAtFilter _ _) hks.continuous.continuousAt
  have hHs : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hHd x).differentiableAt, ?_⟩
    rwa [show deriv H = k from funext fun x => (hHd x).deriv]
  have hH1 : H 1 = 1 := by
    have hi : IntervalIntegrable (fun x => c * (1 - χ x)) volume 0 1 :=
      (continuous_const.mul (continuous_const.sub hχs.continuous)).intervalIntegrable _ _
    simp only [hH, hk]
    rw [integral_add (hgs.continuous.intervalIntegrable _ _) hi,
      intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ (by linarith)]
    ring
  -- a positive lower bound of the derivative
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hks.continuous.continuousOn
  set m := min (k x₀) c with hm
  have hmpos : 0 < m := lt_min (hkpos _) hcpos
  have hmk : ∀ x, m ≤ k x := fun x => by
    by_cases hx : x ∈ Icc (-1 : ℝ) 2
    · exact (min_le_left _ _).trans (hx₀ hx)
    · simp only [mem_Icc, not_and_or, not_le] at hx
      have : χ x = 0 := by
        rcases hx with hx | hx
        · exact hzero x (by rw [abs_of_neg (by linarith)]; linarith)
            (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hzero x (by rw [abs_of_pos (by linarith)]; linarith)
            (by rw [abs_of_pos (by linarith)]; linarith)
      simp only [hk, hg, this, zero_mul, zero_add, sub_zero, mul_one]
      exact min_le_right _ _
  have hgrow : ∀ a b, a ≤ b → m * (b - a) ≤ H b - H a := fun a b hab =>
    (convex_univ (𝕜 := ℝ) (E := ℝ)).mul_sub_le_image_sub_of_le_deriv hHs.continuous.continuousOn
      (hHs.differentiable (by simp)).differentiableOn
      (fun x _ => by rw [(hHd x).deriv]; exact hmk x) a trivial b trivial hab
  have hmono : StrictMono H :=
    strictMono_of_deriv_pos fun x => by rw [(hHd x).deriv]; exact hkpos x
  obtain ⟨φ, hφ, hl, hr⟩ := Port.PlaneCurves.exists_smooth_inverse hHs
    (fun x => by rw [(hHd x).deriv]; exact hkpos x)
    (tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 0] with x hx
      have := hgrow 0 x hx
      simp only [hH, integral_same, sub_zero] at this
      exact this) (tendsto_id.const_mul_atTop hmpos))
    (tendsto_atBot_mono' atBot (by
      filter_upwards [eventually_le_atBot 0] with x hx
      have := hgrow x 0 hx
      simp only [hH, integral_same, zero_sub] at this
      show H x ≤ m * x
      simp only [hH]
      linarith) (tendsto_id.const_mul_atBot hmpos))
  have hgerm : ∀ p ∈ ({0, 1} : Set ℝ), H =ᶠ[𝓝 p] h := by
    intro p hp
    have hball : ∀ x ∈ Ioo (p - ε / 2) (p + ε / 2), x ∈ U ∧ k x = deriv h x := by
      intro x hx
      have hval : χ x = 1 := by
        have hd' : |x - p| ≤ ε / 2 :=
          abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rcases hp with rfl | rfl
        · rw [sub_zero] at hd'
          have e0 : χ₀ x = 1 := χ₀.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hd')
          have e1 : χ₁ x = 0 := hsupp₁ x (by
            rw [abs_of_neg (by linarith [(abs_le.1 hd').2])]; linarith [(abs_le.1 hd').2])
          simp [hχ, e0, e1]
        · have e0 : χ₁ x = 1 := χ₁.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq]; exact hd')
          have e1 : χ₀ x = 0 := hsupp₀ x (by
            rw [abs_of_pos (by linarith [(abs_le.1 hd').1])]; linarith [(abs_le.1 hd').1])
          simp [hχ, e0, e1]
      exact ⟨(hpos x (by simp [hval])).1, by simp [hk, hg, hval]⟩
    have hp' : H p = h p := by
      rcases hp with rfl | rfl
      · simp [hH, h0]
      · rw [hH1, h1]
    refine Filter.eventually_of_mem (Ioo_mem_nhds (a := p - ε / 2) (b := p + ε / 2) (by linarith)
      (by linarith)) ?_
    exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (hHs.differentiable (by simp)).differentiableOn
      ((hh.differentiableOn (by simp)).mono fun x hx => (hball x hx).1)
      (fun x hx => (hHd x).deriv.trans (hball x hx).2) ⟨by linarith, by linarith⟩ hp'
  refine ⟨H, φ, hHs, hφ, hmono, fun x => ?_, hl, hr, by simp [hH], hH1, hgerm 0 (by simp),
    hgerm 1 (by simp)⟩
  have hd := ((hφ.differentiable (by simp) x).hasDerivAt)
  have := ((hHd (φ x)).comp x hd).unique
    ((hasDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hr))
  nlinarith [hkpos (φ x)]

end Sutured

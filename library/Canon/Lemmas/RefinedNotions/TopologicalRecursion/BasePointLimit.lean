/-
Finite parts over short paths from a ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase

/-!
# Short paths from a ramification point

Let a path start at a ramification point `a`.  As its end point tends to `a`, the finite parts of
the integrals of the Taylor coefficients of the Bergman kernel grow like the powers of the inverse
of a coordinate, and the integral of `(v - v(a)) du` is of the third order in it.

## Main results

* `RefinedNotions.TopologicalRecursion.hasFinitePart_comp_mul`: finite parts over a part of a path.
* `RefinedNotions.TopologicalRecursion.tendsto_pow_mul_polarForm`: those of the polar forms.
* `RefinedNotions.TopologicalRecursion.tendsto_action_div`: the integral of `(v - v(a)) du`.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory MeasureTheory
open Supplements.RamifiedRoot StableMappingClass.Moduli
open FurtherTheory.RiemannRelations (formOf_eq_chartCoeff contDiffAt_chart)
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

/-- The finite part of an integral over the part of a path up to the time `s`. -/
theorem hasFinitePart_comp_mul {z f : ℝ → ℂ} {c : ℂ} (h : HasFinitePart z f c) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasFinitePart (fun t => z (s * t)) (fun t => s * f (s * t)) (c - ∫ t in s..1, f t) := by
  obtain ⟨hz, hf, P, hP, hlim⟩ := h
  have h0 : Tendsto (fun t : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => s * t) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (mul_zero s)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hs.1 ht
  have h1 : ∀ r ∈ Ioc (0 : ℝ) 1, s * r ∈ Ioc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_pos hs.1 hr.1, mul_le_one₀ hs.2 hr.1.le hr.2⟩
  have h2 : ∀ r ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume (s * r) s := fun r hr =>
    (hf _ (h1 r hr)).trans (hf s hs).symm
  refine ⟨hz.comp h0, fun r hr => ?_, P, hP, ?_⟩
  · have h3 := (h2 r hr).comp_mul_left (c := s)
    rw [mul_div_cancel_left₀ _ hs.1.ne', div_self hs.1.ne'] at h3
    exact h3.const_mul _
  · refine ((hlim.comp h0).sub_const (∫ t in s..1, f t)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have h3 : ∫ t in r..1, (s : ℂ) * f (s * t) = ∫ t in (s * r)..s, f t := by
      have h4 := intervalIntegral.smul_integral_comp_mul_left (f := f) (a := r) (b := 1) s
      rw [mul_one] at h4
      rw [← h4, intervalIntegral.integral_const_mul]
      rfl
    have h4 := intervalIntegral.integral_add_adjacent_intervals (h2 r hr) (hf s hs)
    simp only [Function.comp_apply, h3, ← h4]
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A form along the part of a path up to the time `s`. -/
theorem formAlong_comp_mul (φ : X → ℂ) (γ : ℝ → X) (s t : ℝ) :
    formAlong φ (fun t => γ (s * t)) t = s * formAlong φ γ (s * t) := by
  have h : velocity (fun t => γ (s * t)) t = s * velocity γ (s * t) :=
    deriv_comp_mul_left s (extChartAt 𝓘(ℂ) (γ (s * t)) ∘ γ) t
  rw [formAlong, formAlong, h]
  ring

/-- The integral from a point near `0` on, for an integrand with the primitive `F` near `0`. -/
theorem exists_integral_eq_sub {f F : ℝ → ℂ} (hf : ContinuousOn f (Ioc 0 1))
    (hF : ∀ᶠ s in 𝓝[>] 0, HasDerivAt F (f s) s) :
    ∃ C : ℂ, ∀ᶠ s in 𝓝[>] 0, ∫ t in s..1, f t = C - F s := by
  obtain ⟨s₀, hs₀ : 0 < s₀, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hF.and (Ioc_mem_nhdsGT zero_lt_one))
  have h3 : s₀ ∈ Ioc (0 : ℝ) 1 := (h2 ⟨hs₀, le_rfl⟩).2
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume s t :=
    fun s hs t ht => (hf.mono (ordConnected_Ioc.uIcc_subset hs ht)).intervalIntegrable
  refine ⟨F s₀ + ∫ t in s₀..1, f t, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
  have h5 : s ∈ Ioc (0 : ℝ) 1 := (h2 hs).2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI s h5 s₀ h3)
    (hI s₀ h3 1 (right_mem_Ioc.2 zero_lt_one)), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (fun t ht => ?_) (hI s h5 s₀ h3)]
  · ring
  · rw [uIcc_of_le hs.2] at ht
    exact (h2 ⟨hs.1.trans_le ht.1, ht.2⟩).1

/-- The coordinate of a point of the path near its starting point. -/
theorem tendsto_chart {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0) :
    Tendsto (fun s => chartAt ℂ (γ 0) (γ s)) (𝓝[>] 0) (𝓝[≠] (chartAt ℂ (γ 0) (γ 0))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(contDiffAt_chart hγ 0).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [h0, mem_nhdsWithin_of_mem_nhds (eventually_chart hγ 0)] with s h7 h8 h9
  exact h7 ((chartAt ℂ (γ 0)).injOn h8.1 (mem_chart_source ℂ (γ 0)) h9)

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}
  {γ : ℝ → X}

/-- **The polar forms at the starting point.**  Their finite parts over a short path grow like a
power of the inverse of the coordinate. -/
theorem tendsto_pow_mul_polarForm {hAB : IsMarking A B} {K : X → X → ℂ} (hK : IsNormalised hAB K)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ≠ γ 0) (k : ℕ) (c : ℂ) :
    Tendsto (fun s => (chartAt ℂ (γ 0) (γ s) - chartAt ℂ (γ 0) (γ 0)) ^ (k + 1) *
      (c - ∫ t in s..1, formAlong (polarForm K (γ 0) k) γ t)) (𝓝[>] 0) (𝓝 (-1)) := by
  have h0' : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs using h0 s hs
  have hw := tendsto_chart hγ h0'
  obtain ⟨h, hh, h1⟩ := exists_polarForm_eq hK (γ 0) k
  obtain ⟨H, hH, h2, -⟩ := exists_valueDiff_eq_sub hh
  set e := chartAt ℂ (γ 0)
  set c₀ := e (γ 0) with hc₀
  have hf : ContinuousOn (formAlong (polarForm K (γ 0) k) γ) (Ioc 0 1) :=
    continuousOn_formAlong hγ fun t ht => analyticAt_polarForm hK (h0 t ht) k
  have h3 : ∀ᶠ w in 𝓝[≠] c₀, HasDerivAt (fun w => -((w - c₀) ^ (k + 1))⁻¹ + H w)
      (chartCoeff (polarForm K (γ 0) k) (γ 0) w) w := by
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds hH.eventually_analyticAt, self_mem_nhdsWithin]
      with w h3 h4 h5 (h6 : w ≠ _)
    have h7 : w - c₀ ≠ 0 := sub_ne_zero.2 h6
    have h8 := ((((hasDerivAt_id w).sub_const c₀).fun_pow (k + 1)).fun_inv
      (pow_ne_zero _ h7)).fun_neg
    refine (h8.fun_add h5.differentiableAt.hasDerivAt).congr_deriv ?_
    rw [h3, h4]
    simp only [id, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    refine congrArg (· + _) ?_
    show _ = ((k : ℂ) + 1) / (w - c₀) ^ (k + 2)
    field_simp
    ring
  obtain ⟨C, hC⟩ := exists_integral_eq_sub
    (F := fun s => -((e (γ s) - c₀) ^ (k + 1))⁻¹ + H (e (γ s))) hf (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_chart hγ 0), hw.eventually h3]
        with s h9 h10
      refine (h10.scomp s h9.2.hasDerivAt).congr_deriv ?_
      rw [formAlong_eq_formOf _ hγ.continuous (e := chartMem (γ 0)) h9.1 h9.2,
        formOf_eq_chartCoeff _ ((chartAt ℂ (γ 0)).map_source h9.1)]
      exact mul_comm _ _)
  have hw0 : Tendsto (fun s => e (γ s) - c₀) (𝓝[>] 0) (𝓝 0) := by
    have := (hw.mono_right nhdsWithin_le_nhds).sub_const c₀
    rwa [sub_self] at this
  have hH0 : Tendsto (fun s => H (e (γ s))) (𝓝[>] 0) (𝓝 (H c₀)) :=
    hH.continuousAt.tendsto.comp (hw.mono_right nhdsWithin_le_nhds)
  have h4 : Tendsto (fun s => (e (γ s) - c₀) ^ (k + 1) * (c - C + H (e (γ s))) - 1) (𝓝[>] 0)
      (𝓝 (-1)) := by
    have h5 := (((hw0.pow (k + 1)).mul (hH0.const_add (c - C))).sub_const 1)
    simpa using h5
  refine h4.congr' ?_
  filter_upwards [hC, hw.eventually self_mem_nhdsWithin] with s h5 (h6 : e (γ s) ≠ c₀)
  have h7 : e (γ s) - c₀ ≠ 0 := sub_ne_zero.2 h6
  rw [h5]
  field_simp
  ring

variable {x ℓ : X → ℂ} {d : ℕ} {S : SpectralCurve x ℓ A B d}

/-- **The integral of `(v - v(a)) du`** over a short path is of third order in the coordinate, with
the coefficient `u'' v' / 3`. -/
theorem tendsto_action_div (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ha : γ 0 ∈ S.ramification)
    (h0 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ≠ γ 0) {v : ℝ → ℂ} (hv : IsLogBranch ℓ γ v) :
    Tendsto (fun s => (∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) /
      (chartAt ℂ (γ 0) (γ s) - chartAt ℂ (γ 0) (γ 0)) ^ 3) (𝓝[>] 0)
        (𝓝 (deriv (chartCoeff S.du (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) * S.dv (γ 0) / 3)) := by
  have h0' : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs using h0 s hs
  have hw := tendsto_chart hγ h0'
  obtain ⟨hℓ, hℓ0⟩ := S.regular _ ha
  obtain ⟨-, -, -, -, hdx, hdx0, -⟩ :
    IsDeckInvolution (chartCoeff S.du (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) (S.conj (γ 0)) :=
      S.isDeckInvolution_conj _ ha
  set L := ℓ ∘ (extChartAt 𝓘(ℂ) (γ 0)).symm with hL
  set c := extChartAt 𝓘(ℂ) (γ 0) (γ 0) with hc
  have hLc : L c = ℓ (γ 0) := congrArg ℓ (extChartAt_to_inv (γ 0))
  set V : ℂ → ℂ := fun w => Complex.log (L w / L c) with hV
  have hLc1 : L c / L c = 1 := div_self (hLc ▸ hℓ0)
  have hVa : AnalyticAt ℂ V c :=
    (hℓ.fun_div analyticAt_const (hLc ▸ hℓ0)).clog (by rw [hLc1]; exact Complex.one_mem_slitPlane)
  have hVc : V c = 0 := by
    show Complex.log (L c / L c) = 0
    rw [hLc1, Complex.log_one]
  have hVd : deriv V c = S.dv (γ 0) := by
    have h1 := ((hℓ.differentiableAt.hasDerivAt).div_const (L c)).clog
      (by rw [hLc1]; exact Complex.one_mem_slitPlane)
    rw [h1.deriv, hLc1, div_one]
    rfl
  set U := chartCoeff S.du (γ 0) with hU
  set G : ℂ → ℂ := fun w => dslope V c w * dslope U c w with hG
  have hGa : AnalyticAt ℂ G c := (analyticAt_dslope_self hVa).fun_mul (analyticAt_dslope_self hdx)
  have hVU : ∀ w, V w * U w = (w - c) ^ 2 * G w := fun w => by
    have h1 : V w = (w - c) * dslope V c w := by rw [← smul_eq_mul, sub_smul_dslope, hVc, sub_zero]
    have h2 : U w = (w - c) * dslope U c w := by
      rw [← smul_eq_mul, sub_smul_dslope, hdx0, sub_zero]
    rw [h1, h2]
    ring
  set η : X → ℂ := fun p => V (extChartAt 𝓘(ℂ) (γ 0) p) * S.du p with hη
  have hη1 : chartCoeff η (γ 0) =ᶠ[𝓝 c] fun w => (w - c) ^ 2 * G w := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) (γ 0)] with w hw
    rw [← hVU, chartCoeff, hη]
    simp only [(extChartAt 𝓘(ℂ) (γ 0)).right_inv hw]
    exact mul_assoc _ _ _
  have hηa : AnalyticAt ℂ (chartCoeff η (γ 0)) c :=
    (((analyticAt_id.fun_sub analyticAt_const).fun_pow 2).fun_mul hGa).congr hη1.symm
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_continuousAt_formAlong hγ hηa)
  obtain ⟨W, hW, hW1, hW2⟩ := exists_primitive (s := Metric.ball 0 ε) hγ
    (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo)
    (fun t ht => (h1 t ht).continuousWithinAt) hηa
  have hWf : deriv W =ᶠ[𝓝 c] fun w => (w - c) ^ 2 * G w := by
    filter_upwards [hW1, hη1, (chartAt ℂ (γ 0)).open_target.mem_nhds (mem_chart_target ℂ (γ 0))]
      with w h2 h3 h4
    rw [h2, formOf_eq_chartCoeff _ h4, h3]
  have hT : ∀ k : ℕ, ((k : ℂ) + 1) * taylorCoeff c (k + 1) W =
      residue (fun w => (w - c) ^ 2 * G w / (w - c) ^ (k + 1)) c := fun k => by
    rw [← taylorCoeff_deriv, taylorCoeff_congr hWf]
    exact (residue_div_pow (g := fun w => (w - c) ^ 2 * G w)
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow 2).fun_mul hGa) k).symm
  have hne : ∀ᶠ w in 𝓝[≠] c, w - c ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with w hw using sub_ne_zero.2 hw
  have hT1 : taylorCoeff c 1 W = 0 := by
    have h2 := hT 0
    rw [residue_congr (g := fun w => (w - c) * G w) (by
      filter_upwards [hne] with w hw
      field_simp
      ring), residue_eq_zero_of_analyticAt (f := fun w => (w - c) * G w)
        ((analyticAt_id.fun_sub analyticAt_const).fun_mul hGa)] at h2
    simpa using h2
  have hT2 : taylorCoeff c 2 W = 0 := by
    have h2 := hT 1
    rw [residue_congr (g := G) (by
      filter_upwards [hne] with w hw
      field_simp
      ring), residue_eq_zero_of_analyticAt hGa] at h2
    have h3 : ((1 : ℕ) : ℂ) + 1 ≠ 0 := by norm_num
    exact (mul_eq_zero.1 h2).resolve_left h3
  have hT3 : taylorCoeff c 3 W = G c / 3 := by
    have h2 := hT 2
    rw [residue_congr (g := fun w => G w / (w - c)) (by
      filter_upwards [hne] with w hw
      field_simp
      ring), residue_div_sub hGa] at h2
    rw [← h2]
    push_cast
    ring
  have hWc : AnalyticAt ℂ W c := hW
  obtain ⟨r, hr, hWr⟩ := exists_eq_sum_taylorCoeff hWc 4
  have hGc : G c = deriv U c * S.dv (γ 0) := by
    show dslope V c c * dslope U c c = _
    rw [dslope_same, dslope_same, hVd, mul_comm]
  have h2 : Tendsto (fun s => G c / 3 + (chartAt ℂ (γ 0) (γ s) - c) * r (chartAt ℂ (γ 0) (γ s)))
      (𝓝[>] 0) (𝓝 (deriv U c * S.dv (γ 0) / 3)) := by
    have h3 := hw.mono_right nhdsWithin_le_nhds
    have h4 := ((h3.sub_const c).mul (hr.continuousAt.tendsto.comp h3)).const_add (G c / 3)
    rw [show chartAt ℂ (γ 0) (γ 0) = c from rfl, sub_self, zero_mul, add_zero, hGc] at h4
    rw [hGc]
    exact h4
  refine h2.congr' ?_
  have hv0 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), v t - v 0 = V (chartAt ℂ (γ 0) (γ t)) := by
    have h3 : Tendsto (fun t => v t - v 0) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have := (hv.1 0 (left_mem_Icc.2 zero_le_one)).tendsto.sub_const (v 0)
      rwa [sub_self] at this
    filter_upwards [h3.eventually (Metric.ball_mem_nhds 0 Real.pi_pos), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_chart hγ 0)] with t ht ht1 ht2
    rw [dist_zero_right] at ht
    have h4 := (Complex.abs_im_le_norm _).trans_lt ht
    rw [abs_lt] at h4
    have h5 : L (chartAt ℂ (γ 0) (γ t)) = ℓ (γ t) := congrArg ℓ ((chartAt ℂ (γ 0)).left_inv ht2.1)
    show _ = Complex.log (L (chartAt ℂ (γ 0) (γ t)) / L c)
    rw [h5, hLc, ← hv.2 t ht1, ← hv.2 0 (left_mem_Icc.2 zero_le_one), ← Complex.exp_sub,
      Complex.log_exp h4.1 h4.2.le]
  obtain ⟨ε', hε', h3⟩ := Metric.mem_nhdsWithin_iff.1 hv0
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((s, 0) : ℝ × ℝ).1 ∈ Metric.ball (0 : ℝ) ε →
      ((s, 0) : ℝ × ℝ).2 ∈ Metric.ball (0 : ℝ) ε → ∫ r in (0 : ℝ)..s, formAlong η γ r =
        W ((chartMem (γ 0)).1 (γ s)) - W ((chartMem (γ 0)).1 (γ 0)) :=
    ((Continuous.tendsto' (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) 0 (0, 0) rfl).mono_left
      nhdsWithin_le_nhds).eventually hW2
  filter_upwards [h4, Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hε', Ioc_mem_nhdsGT zero_lt_one,
    hw.eventually self_mem_nhdsWithin] with s h5 h6 h7 h8 (h9 : _ ≠ _)
  have h10 := h5 (by rw [mem_ball_zero_iff, Real.norm_of_nonneg h6.1.le]; exact h6.2)
    (Metric.mem_ball_self hε)
  have h11 : ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t = ∫ t in (0 : ℝ)..s,
      formAlong η γ t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h8.1.le] at ht
    have h12 : v t - v 0 = V (chartAt ℂ (γ 0) (γ t)) := h3 ⟨by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt h7.2, ht.1, ht.2.trans h8.2⟩
    show (v t - v 0) * (S.du (γ t) * velocity γ t) = V (chartAt ℂ (γ 0) (γ t)) * S.du (γ t) *
      velocity γ t
    rw [h12, mul_assoc]
  have h12 : chartAt ℂ (γ 0) (γ s) - c ≠ 0 := sub_ne_zero.2 h9
  have h13 : W ((chartMem (γ 0)).1 (γ s)) - W ((chartMem (γ 0)).1 (γ 0)) =
      (chartAt ℂ (γ 0) (γ s) - c) ^ 3 *
        (G c / 3 + (chartAt ℂ (γ 0) (γ s) - c) * r (chartAt ℂ (γ 0) (γ s))) := by
    show W (chartAt ℂ (γ 0) (γ s)) - W c = _
    rw [hWr, hWr c]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hT1, hT2, hT3]
    ring
  rw [h11, h10, h13]
  show _ = _ / (chartAt ℂ (γ 0) (γ s) - c) ^ 3
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 h12)]

end RefinedNotions.TopologicalRecursion

end

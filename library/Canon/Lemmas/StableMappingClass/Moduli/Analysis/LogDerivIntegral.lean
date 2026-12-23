/-
The generalised argument principle on a disc or an annulus.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The argument principle with a weight on a disc or an annulus

For `g` and `h` holomorphic near the closed annulus `r ≤ ‖z‖ ≤ R`, the zeros of `h` there lying in
the open annulus, the difference of the integrals of `g h' / h` over the two circles is `2 π i`
times the sum of `g` over the zeros, counted with multiplicity. The case `r = 0` is that of a
disc: there the inner integral vanishes.

## Main results

* `StableMappingClass.Moduli.circleIntegral_logDeriv_sub_eq_sum`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {U : Set ℂ} {r R : ℝ}

/-- A function holomorphic near the closed annulus has the same integral over the two circles. -/
theorem circleIntegral_eq_of_annulus (hr : 0 ≤ r) (hrR : r ≤ R) (hU : IsOpen U)
    (hK : closedBall 0 R \ ball 0 r ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∮ z in C(0, R), f z) = ∮ z in C(0, r), f z := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, DifferentiableAt ℂ f z := fun z hz =>
    (hf z (hK hz)).differentiableAt (hU.mem_nhds (hK hz))
  rcases hr.eq_or_lt with rfl | hr
  · rw [circleIntegral.integral_radius_zero]
    simp only [ball_zero, sdiff_empty] at hd hK
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hrR countable_empty
      (hf.continuousOn.mono hK) fun z hz => hd z (ball_subset_closedBall hz.1)
  · exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR
      countable_empty
      (hf.continuousOn.mono hK) fun z hz =>
        hd z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩

/-- The circles bounding the annulus lie in it. -/
theorem sphere_subset_annulus (hrR : r ≤ R) {ρ : ℝ} (hρ : ρ = r ∨ ρ = R) :
    sphere (0 : ℂ) ρ ⊆ closedBall 0 R \ ball 0 r := fun z hz => by
  rw [mem_sphere_zero_iff_norm] at hz
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩
  · rcases hρ with rfl | rfl <;> linarith
  · rw [mem_ball_zero_iff] at h
    rcases hρ with rfl | rfl <;> linarith

/-- A point of the open annulus, or of the open disc if `r = 0`. -/
theorem mem_annulus_of_lt {w : ℂ} (hw : ‖w‖ < R ∧ (r = 0 ∨ r < ‖w‖)) :
    w ∈ closedBall (0 : ℂ) R \ ball 0 r := by
  refine ⟨mem_closedBall_zero_iff.2 hw.1.le, fun h => ?_⟩
  rw [mem_ball_zero_iff] at h
  rcases hw.2 with rfl | h'
  · exact (norm_nonneg w).not_gt h
  · exact h.not_gt h'

/-- The integral of `g z / (z - w)` over the boundary of the annulus is `2 π i g w`. -/
theorem circleIntegral_div_sub_sub (hr : 0 ≤ r) (hrR : r ≤ R) (hU : IsOpen U)
    (hK : closedBall 0 R \ ball 0 r ⊆ U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {w : ℂ}
    (hw : ‖w‖ < R ∧ (r = 0 ∨ r < ‖w‖)) :
    (∮ z in C(0, R), g z / (z - w)) - (∮ z in C(0, r), g z / (z - w)) =
      2 * Real.pi * Complex.I * g w := by
  have hwU : w ∈ U := hK (mem_annulus_of_lt hw)
  have hd : DifferentiableOn ℂ (dslope g w) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hwU)).2 hg
  have hsplit : ∀ ρ, 0 < ρ → ‖w‖ ≠ ρ → (ρ = r ∨ ρ = R) → (∮ z in C(0, ρ), g z / (z - w)) =
      (∮ z in C(0, ρ), dslope g w z) + g w * ∮ z in C(0, ρ), (z - w)⁻¹ := by
    intro ρ hρ hne hρ'
    have hz : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ w := fun z hz h => hne (by
      rw [← h, mem_sphere_zero_iff_norm.1 hz])
    have h1 : CircleIntegrable (fun z => g w * (z - w)⁻¹) 0 ρ :=
      ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z h => sub_ne_zero.2 (hz z h)))
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add
      ((hd.continuousOn.mono ((sphere_subset_annulus hrR hρ').trans hK)).circleIntegrable hρ.le) h1]
    refine circleIntegral.integral_congr hρ.le fun z h => ?_
    have h0 : z - w ≠ 0 := sub_ne_zero.2 (hz z h)
    rw [dslope_of_ne _ (hz z h), slope_def_field]
    field_simp
    ring
  have hR : 0 < R := (norm_nonneg w).trans_lt hw.1
  rw [hsplit R hR hw.1.ne (Or.inr rfl), circleIntegral.integral_sub_inv_of_mem_ball
    (mem_ball_zero_iff.2 hw.1), circleIntegral_eq_of_annulus hr hrR hU hK hd]
  rcases hr.eq_or_lt with hr0 | hr0
  · subst hr0
    simp only [circleIntegral.integral_radius_zero]
    ring
  · have hw' : r < ‖w‖ := hw.2.resolve_left hr0.ne'
    have hzero : (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
      have hne : ∀ z ∈ closedBall (0 : ℂ) r, z - w ≠ 0 := fun z hz h => by
        rw [mem_closedBall_zero_iff, sub_eq_zero.1 h] at hz
        exact hz.not_gt hw'
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
        ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun z hz => ?_
      exact (differentiableAt_id.sub_const w).inv (hne z (ball_subset_closedBall hz.1))
    rw [hsplit r hr0 hw'.ne' (Or.inl rfl), hzero]
    ring

/-- A zero of finite order splits off as a power of `z - w`. -/
theorem exists_eq_pow_mul {h : ℂ → ℂ} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) {w : ℂ}
    (hw : w ∈ U) {n : ℕ} (hn : analyticOrderAt h w = n) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k U ∧ k w ≠ 0 ∧ h = fun z => (z - w) ^ n * k z := by
  obtain ⟨g₀, hg₀, hg₀w, hev⟩ :=
    ((hh.analyticAt (hU.mem_nhds hw)).analyticOrderAt_eq_natCast).1 hn
  set k := Function.update (fun z => h z / (z - w) ^ n) w (g₀ w)
  have hkw : k w = g₀ w := Function.update_self ..
  have hkne : ∀ z, z ≠ w → k z = h z / (z - w) ^ n := fun z hz => Function.update_of_ne hz ..
  refine ⟨k, fun z hz => DifferentiableAt.differentiableWithinAt ?_, hkw ▸ hg₀w, funext fun z => ?_⟩
  · rcases eq_or_ne z w with rfl | hzw
    · refine hg₀.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      rcases eq_or_ne y z with rfl | hyz
      · exact hkw
      · rw [hkne y hyz, hy, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.2 hyz))]
    · have hd : DifferentiableAt ℂ (fun y => h y / (y - w) ^ n) z :=
        ((hh z hz).differentiableAt (hU.mem_nhds hz)).div (by fun_prop)
          (pow_ne_zero n (sub_ne_zero.2 hzw))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hzw] with y hy using hkne y hy
  · rcases eq_or_ne z w with rfl | hzw
    · rw [hkw]
      simpa using hev.self_of_nhds
    · rw [hkne z hzw, mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.2 hzw))]

/-- **The argument principle with a weight.** -/
theorem circleIntegral_logDeriv_sub_eq_sum (hr : 0 ≤ r) (hrR : r ≤ R) (hU : IsOpen U)
    (hK : closedBall 0 R \ ball 0 r ⊆ U) {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hh : DifferentiableOn ℂ h U) (s : Finset ℂ) (n : ℂ → ℕ)
    (hs : ∀ w ∈ s, ‖w‖ < R ∧ (r = 0 ∨ r < ‖w‖))
    (hn : ∀ w ∈ s, analyticOrderAt h w = n w)
    (hz : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, h z = 0 → z ∈ s) :
    (∮ z in C(0, R), g z * deriv h z / h z) - (∮ z in C(0, r), g z * deriv h z / h z) =
      2 * Real.pi * Complex.I * ∑ w ∈ s, n w * g w := by
  classical
  induction s using Finset.induction generalizing h with
  | empty =>
    have hne : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, h z ≠ 0 := fun z hzK h0 =>
      absurd (hz z hzK h0) (Finset.notMem_empty z)
    have hVo : IsOpen (U ∩ {z | h z ≠ 0}) :=
      hh.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have hdh : DifferentiableOn ℂ (deriv h) U := hh.deriv hU
    rw [circleIntegral_eq_of_annulus hr hrR hVo (fun z hzK => ⟨hK hzK, hne z hzK⟩)
      (f := fun z => g z * deriv h z / h z)
      (((hg.mul hdh).mono inter_subset_left).div (hh.mono inter_subset_left) fun z hz => hz.2)]
    simp
  | @insert w s hws ih =>
    obtain ⟨k, hk, hkw, rfl⟩ := exists_eq_pow_mul hU hh (hK (mem_annulus_of_lt
      (hs w (Finset.mem_insert_self w s)))) (hn w (Finset.mem_insert_self w s))
    have hsK : ∀ z ∈ s, z ≠ w := fun z hz h => hws (h ▸ hz)
    have hks : ∀ z ∈ s, analyticOrderAt k z = n z := fun z hzs => by
      rw [← hn z (Finset.mem_insert_of_mem hzs)]
      have hka : AnalyticAt ℂ k z := hk.analyticAt (hU.mem_nhds
        (hK (mem_annulus_of_lt (hs z (Finset.mem_insert_of_mem hzs)))))
      have hp : AnalyticAt ℂ (fun y => (y - w) ^ n w) z := by fun_prop
      refine (Eq.trans (analyticOrderAt_mul hp hka) ?_).symm
      rw [hp.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (sub_ne_zero.2 (hsK z hzs))), zero_add]
    have hkz : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, k z = 0 → z ∈ s := fun z hzK h0 =>
      Finset.mem_of_mem_insert_of_ne (hz z hzK (by simp [h0]))
        fun h => hkw (h ▸ h0)
    have ih := ih hk (fun z hzs => hs z (Finset.mem_insert_of_mem hzs)) hks hkz
    rw [Finset.sum_insert hws, mul_add, ← ih]
    obtain ⟨hwR, hwr⟩ := hs w (Finset.mem_insert_self w s)
    have hrhs := circleIntegral_div_sub_sub hr hrR hU hK hg ⟨hwR, hwr⟩
    have hsplit : ∀ ρ, 0 < ρ → (ρ = r ∨ ρ = R) →
        (∮ z in C(0, ρ), g z * deriv (fun z => (z - w) ^ n w * k z) z / ((z - w) ^ n w * k z)) =
          n w * (∮ z in C(0, ρ), g z / (z - w)) + ∮ z in C(0, ρ), g z * deriv k z / k z := by
      intro ρ hρ hρ'
      have hsub := sphere_subset_annulus hrR hρ'
      have hnw : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ w := by
        intro z hz' hzw
        rw [mem_sphere_zero_iff_norm, hzw] at hz'
        rcases hρ' with h | h <;> rcases hwr with h' | h' <;> linarith
      have hk0 : ∀ z ∈ sphere (0 : ℂ) ρ, k z ≠ 0 := fun z hz' h0 => by
        have hzs := hs z (Finset.mem_insert_of_mem (hkz z (hsub hz') h0))
        rw [mem_sphere_zero_iff_norm] at hz'
        rcases hρ' with h | h <;> rcases hzs.2 with h' | h' <;> linarith [hzs.1]
      have hgc := hg.continuousOn.mono (hsub.trans hK)
      have h1 : CircleIntegrable (fun z => (n w : ℂ) * (g z / (z - w))) 0 ρ :=
        ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul (hgc.div (by fun_prop)
          fun z hz' => sub_ne_zero.2 (hnw z hz')))
      have h2 : CircleIntegrable (fun z => g z * deriv k z / k z) 0 ρ :=
        ContinuousOn.circleIntegrable hρ.le ((hgc.mul ((hk.deriv hU).continuousOn.mono
          (hsub.trans hK))).div (hk.continuousOn.mono (hsub.trans hK)) hk0)
      rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add h1 h2]
      refine circleIntegral.integral_congr hρ.le fun z hz' => ?_
      have hzw := sub_ne_zero.2 (hnw z hz')
      have hl := logDeriv_mul (f := fun y : ℂ => (y - w) ^ n w) (g := k) z (pow_ne_zero _ hzw)
        (hk0 z hz') (by fun_prop) ((hk z (hK (hsub hz'))).differentiableAt
          (hU.mem_nhds (hK (hsub hz'))))
      rw [logDeriv_fun_pow (by fun_prop)] at hl
      simp only [logDeriv_apply, deriv_sub_const, deriv_id''] at hl
      simp only [mul_div_assoc]
      rw [hl]
      ring
    have hR : 0 < R := (norm_nonneg w).trans_lt hwR
    rw [hsplit R hR (Or.inr rfl)]
    rcases hr.eq_or_lt with hr0 | hr0
    · subst hr0
      simp only [circleIntegral.integral_radius_zero, sub_zero] at hrhs ⊢
      linear_combination (n w : ℂ) * hrhs
    · rw [hsplit r hr0 (Or.inl rfl)]
      linear_combination (n w : ℂ) * hrhs

end StableMappingClass.Moduli

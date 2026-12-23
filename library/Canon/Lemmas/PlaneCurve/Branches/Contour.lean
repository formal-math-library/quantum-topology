/-
Circle integrals with a parameter and the zeros of a holomorphic function in a disc.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Contour integrals

A circle integral of a continuous function that is holomorphic in a parameter is holomorphic in
the parameter, and the integral of `w` times the logarithmic derivative of a holomorphic function
`h` over a circle on which `h` does not vanish is `2πi` times the sum of `w` over the zeros of `h`
inside, counted with their multiplicities.

## Main results

* `Complex.differentiableOn_circleIntegral_param`.
* `Complex.finite_zeros_closedBall`.
* `Complex.exists_circleIntegral_mul_logDeriv_eq_sum`.
-/

open Metric Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Complex

/-- A circle integral of a jointly continuous function that is holomorphic in the parameter is
holomorphic in the parameter. -/
theorem differentiableOn_circleIntegral_param {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {η : ℝ}
    (hη : 0 ≤ η) {K : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun z : ℂ × ℂ => K z.1 z.2) (U ×ˢ sphere c η))
    (hd : ∀ y ∈ sphere c η, DifferentiableOn ℂ (K · y) U) :
    DifferentiableOn ℂ (fun x => ∮ y in C(c, η), K x y) U := by
  intro x₀ hx₀
  obtain ⟨d, hd0, hdU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ d).prod (isCompact_sphere c η)).exists_bound_of_continuousOn
    (hK.mono (prod_mono_left hdU))
  have hcirc : ∀ θ : ℝ, circleMap c η θ ∈ sphere c η := circleMap_mem_sphere c hη
  have hbound : ∀ θ : ℝ, ∀ x ∈ ball x₀ (d / 2),
      ‖deriv (fun u => K u (circleMap c η θ)) x‖ ≤ M / (d / 2) := by
    intro θ x hx
    have hsub : closedBall x (d / 2) ⊆ closedBall x₀ d :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hx])
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hd0) ?_ fun u hu => ?_
    · exact ((hd _ (hcirc θ)).mono (hsub.trans hdU)).diffContOnCl_ball subset_rfl
    · exact hM (u, circleMap c η θ) ⟨hsub (sphere_subset_closedBall hu), hcirc θ⟩
  have hcont : ∀ x ∈ U, Continuous fun θ : ℝ => deriv (circleMap c η) θ • K x (circleMap c η θ) := by
    intro x hx
    have h1 : Continuous fun θ : ℝ => K x (circleMap c η θ) :=
      hK.comp_continuous (continuous_const.prodMk (continuous_circleMap c η))
        fun θ => ⟨hx, hcirc θ⟩
    simp only [deriv_circleMap, smul_eq_mul]
    exact ((continuous_circleMap 0 η).mul continuous_const).mul h1
  have hderiv : AEStronglyMeasurable (fun θ : ℝ =>
      deriv (circleMap c η) θ • deriv (fun u => K u (circleMap c η θ)) x₀)
      (volume.restrict (Ι 0 (2 * π))) := by
    set h : ℕ → ℂ := fun n => (((d / 2) * (1 / 2) ^ n : ℝ) : ℂ) with hh
    have hh0 : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (d / 2)).ofReal
        simpa [h] using this
      · simp [h, hd0.ne']
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n θ =>
      deriv (circleMap c η) θ • ((h n)⁻¹ •
        (K (x₀ + h n) (circleMap c η θ) - K x₀ (circleMap c η θ)))) (fun n => ?_) ?_
    · have hn : x₀ + h n ∈ U := hdU <| by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        nlinarith [pow_le_one₀ (n := n) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)]
      refine Continuous.aestronglyMeasurable ?_
      simp only [smul_comm (deriv (circleMap c η) _), smul_sub]
      exact Continuous.sub (((hcont _ hn).const_smul ((h n)⁻¹)))
        ((hcont _ hx₀).const_smul ((h n)⁻¹))
    · refine Eventually.of_forall fun θ => ?_
      exact ((((hd _ (hcirc θ)).differentiableAt (hU.mem_nhds hx₀)).hasDerivAt
        ).tendsto_slope_zero.comp hh0).const_smul _
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => deriv (circleMap c η) θ • K x (circleMap c η θ))
    (F' := fun x θ => deriv (circleMap c η) θ • deriv (fun u => K u (circleMap c η θ)) x)
    (bound := fun _ => η * (M / (d / 2))) (ball_mem_nhds x₀ (half_pos hd0))
    ?_ ?_ hderiv ?_ intervalIntegrable_const ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hx₀] with x hx using (hcont x hx).aestronglyMeasurable
  · exact (hcont x₀ hx₀).intervalIntegrable _ _
  · refine Eventually.of_forall fun θ _ x hx => ?_
    rw [norm_smul]
    gcongr
    · simp [deriv_circleMap, abs_of_nonneg hη]
    · exact hbound θ x hx
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have hxU : x ∈ U := hdU (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
    exact (((hd _ (hcirc θ)).differentiableAt (hU.mem_nhds hxU)).hasDerivAt).fun_const_smul _

/-- A holomorphic function that does not vanish on a circle has finitely many zeros inside. -/
theorem finite_zeros_closedBall {c : ℂ} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball c R)) (h0 : ∀ y ∈ sphere c ρ, h y ≠ 0) :
    {z | z ∈ closedBall c ρ ∧ h z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ h (ball c R) := hh.analyticOnNhd isOpen_ball
  have hne : ∀ z ∈ ball c R, ∀ᶠ w in 𝓝[≠] z, h w ≠ 0 := fun z hz => by
    refine (han z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
    have h1 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball c R).isPreconnected
      hz (he.filter_mono nhdsWithin_le_nhds).frequently
    have hmem : c + ρ ∈ sphere c ρ := by simp [abs_of_nonneg hρ]
    exact h0 _ hmem (h1 (sphere_subset_closedBall.trans (closedBall_subset_ball hρR) hmem))
  have hloc : ∀ z ∈ closedBall c ρ, {w : ℂ | w ≠ z → h w ≠ 0} ∈ 𝓝 z := fun z hz =>
    eventually_nhdsWithin_iff.1 (hne z (closedBall_subset_ball hρR hz))
  obtain ⟨t, ht, hcover⟩ := (isCompact_closedBall c ρ).elim_nhds_subcover _ hloc
  refine t.finite_toSet.subset fun z ⟨hz, hz0⟩ => ?_
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hcover hz)
  by_contra hne'
  exact hzw (fun h => hne' (h ▸ hw)) hz0

/-- The zeros of `h` inside a circle carry multiplicities `m b ≥ 1` for which the integral of
`w * h' / h` over the circle is `2πi ∑ m b * w b`, for every holomorphic weight `w`. -/
theorem exists_circleIntegral_mul_logDeriv_eq_sum {c : ℂ} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (Z : Finset ℂ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball c R))
    (hZ : ∀ z, z ∈ Z ↔ z ∈ closedBall c ρ ∧ h z = 0) (h0 : ∀ y ∈ sphere c ρ, h y ≠ 0) :
    ∃ m : ℂ → ℕ, (∀ b ∈ Z, 1 ≤ m b) ∧ ∀ w : ℂ → ℂ, DifferentiableOn ℂ w (ball c R) →
      (∮ y in C(c, ρ), w y * logDeriv h y) = 2 * π * I * ∑ b ∈ Z, (m b : ℂ) * w b := by
  classical
  induction Z using Finset.induction_on generalizing h with
  | empty =>
    refine ⟨0, by simp, fun w hw => ?_⟩
    rw [Finset.sum_empty, mul_zero]
    have hne : ∀ z ∈ closedBall c ρ, h z ≠ 0 := fun z hz hz0 => by
      simpa using (hZ z).2 ⟨hz, hz0⟩
    have hcont : ContinuousOn (fun y => w y * logDeriv h y) (closedBall c ρ) :=
      (hw.continuousOn.mono (closedBall_subset_ball hρR)).mul
        (((hh.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hρR)).div
          (hh.continuousOn.mono (closedBall_subset_ball hρR)) hne)
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ countable_empty hcont
      fun z hz => ?_
    have hzR : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds (ball_subset_ball hρR.le hz.1)
    exact (hw.differentiableAt hzR).mul (((hh.deriv isOpen_ball).differentiableAt hzR).div
      (hh.differentiableAt hzR) (hne z (ball_subset_closedBall hz.1)))
  | insert b Z hb ih =>
    obtain ⟨hbmem, hb0⟩ := (hZ b).1 (Finset.mem_insert_self b Z)
    have hbR : b ∈ ball c R := closedBall_subset_ball hρR hbmem
    have hbρ : b ∈ ball c ρ := by
      refine mem_ball.2 (lt_of_le_of_ne hbmem fun h => h0 b (mem_sphere.2 h) hb0)
    obtain ⟨p, hp⟩ := (hh.analyticAt (isOpen_ball.mem_nhds hbR))
    have hp0 : p ≠ 0 := by
      intro hp0
      have he : ∀ᶠ z in 𝓝 b, h z = 0 := hp.locally_zero_iff.2 hp0
      obtain ⟨t, htmem, ht⟩ := he.exists_mem
      have hfin := finite_zeros_closedBall hρ hρR hh h0
      have hinf : (t ∩ closedBall c ρ).Infinite :=
        infinite_of_mem_nhds b (inter_mem htmem (mem_of_superset
          (isOpen_ball.mem_nhds hbρ) ball_subset_closedBall))
      exact hinf (hfin.subset fun z hz => ⟨hz.2, ht z hz.1⟩)
    set k := p.order with hk_def
    set v := (Function.swap dslope b)^[k] h with hv_def
    have hv0 : v b ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp0
    have heq : ∀ z, h z = (z - b) ^ k * v z := hp.eq_pow_order_mul_iterate_dslope
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun hk0 => hv0 (by simpa [hk0] using (heq b).symm.trans hb0)
    have hvd : DifferentiableOn ℂ v (ball c R) := by
      have key : ∀ n, DifferentiableOn ℂ ((Function.swap dslope b)^[n] h) (ball c R) := by
        intro n
        induction n with
        | zero => exact hh
        | succ n ihn =>
          rw [Function.iterate_succ', Function.comp_apply]
          exact (differentiableOn_dslope (isOpen_ball.mem_nhds hbR)).2 ihn
      exact key k
    have hvZ : ∀ z, z ∈ Z ↔ z ∈ closedBall c ρ ∧ v z = 0 := by
      intro z
      rcases eq_or_ne z b with rfl | hzb
      · exact ⟨fun h => absurd h hb, fun h => absurd h.2 hv0⟩
      · have := hZ z
        rw [Finset.mem_insert, or_iff_right hzb, heq, mul_eq_zero,
          or_iff_right (pow_ne_zero _ (sub_ne_zero.2 hzb))] at this
        exact this
    have hvs : ∀ y ∈ sphere c ρ, v y ≠ 0 := fun y hy hv => h0 y hy (by rw [heq, hv, mul_zero])
    obtain ⟨m, hm, hint⟩ := ih hvd hvZ hvs
    refine ⟨Function.update m b k, fun z hz => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa using hk
      · rw [Function.update_of_ne (fun h => hb (by rwa [← h]))]
        exact hm z hz
    · have hyb : ∀ y ∈ sphere c ρ, y ≠ b := fun y hy h => h0 y hy (by rw [h, hb0])
      have hsR : sphere c ρ ⊆ ball c R := sphere_subset_closedBall.trans (closedBall_subset_ball hρR)
      have hsum : EqOn (fun y => w y * logDeriv h y)
          (fun y => (k : ℂ) * ((y - b)⁻¹ • w y) + w y * logDeriv v y) (sphere c ρ) := by
        intro y hy
        have hfun : h = fun z => (z - b) ^ k * v z := funext heq
        simp only [smul_eq_mul]
        rw [hfun, logDeriv_mul (f := fun z => (z - b) ^ k) (g := v) y
          (pow_ne_zero _ (sub_ne_zero.2 (hyb y hy))) (hvs y hy)
          (by fun_prop) (hvd.differentiableAt (isOpen_ball.mem_nhds (hsR hy))), logDeriv_apply,
          deriv_fun_pow (by fun_prop), deriv_sub_const, deriv_id'']
        have := sub_ne_zero.2 (hyb y hy)
        rcases k with _ | k
        · omega
        · rw [Nat.add_sub_cancel, pow_succ]
          field_simp
      have hc1 : ContinuousOn (fun y => (k : ℂ) * ((y - b)⁻¹ • w y)) (sphere c ρ) :=
        continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀
          fun y hy => sub_ne_zero.2 (hyb y hy)).smul (hw.continuousOn.mono hsR))
      have hc2 : ContinuousOn (fun y => w y * logDeriv v y) (sphere c ρ) :=
        (hw.continuousOn.mono hsR).mul
          (((hvd.deriv isOpen_ball).continuousOn.mono hsR).div (hvd.continuousOn.mono hsR) hvs)
      rw [circleIntegral.integral_congr hρ hsum,
        circleIntegral.integral_add (hc1.circleIntegrable hρ) (hc2.circleIntegrable hρ),
        circleIntegral.integral_const_mul,
        (hw.mono (closedBall_subset_ball hρR)).circleIntegral_sub_inv_smul hbρ, hint w hw,
        Finset.sum_insert hb, Function.update_self, smul_eq_mul]
      have hupd : ∀ z ∈ Z, (Function.update m b k z : ℂ) * w z = (m z : ℂ) * w z := fun z hz => by
        rw [Function.update_of_ne (fun h => hb (by rwa [← h]))]
      rw [Finset.sum_congr rfl hupd]
      ring

end Complex

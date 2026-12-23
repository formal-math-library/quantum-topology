/-
Continuing a curve that goes down, straight to the apex of a parabola.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Join
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straight tails

A curve inside a parabola that goes down at a time is changed after this time to one that goes down
all the time and ends straight at the apex.

## Main results

* `StatementNotions.OpenModuli.exists_tail`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

theorem monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le)

theorem deriv_step_nonneg {a b : ℝ} (hab : a < b) (u : ℝ) : 0 ≤ deriv (step a b) u :=
  (monotone_step hab).deriv_nonneg

/-- A curve inside the parabola `w ^ 2 < k` that goes down at `u₀` is continued inside it by one
that goes down all the time and ends straight at the apex. -/
theorem exists_tail {k w : ℝ → ℝ} {u₀ : ℝ} (hk : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ k u)
    (hw : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ w u) (h0 : w u₀ ^ 2 < k u₀) (hd : deriv k u₀ < 0) :
    ∃ (K W : ℝ → ℝ) (U C : ℝ), u₀ < U ∧ 0 < C ∧ (∀ᶠ u in 𝓝 u₀, K u = k u ∧ W u = w u) ∧
      (∀ u, u₀ ≤ u → (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ K v ∧ ContDiffAt ℝ ∞ W v) ∧ deriv K u < 0) ∧
      (∀ u ∈ Ico u₀ U, W u ^ 2 < K u) ∧ ∀ᶠ u in 𝓝 U, K u = C * (U - u) ∧ W u = 0 := by
  set C := 1 - deriv k u₀
  have hC : 0 < C := by linarith
  have hdc : ContinuousAt (deriv k) u₀ := by
    have h1 := hk.self_of_nhds.continuousAt_fderiv (by simp)
    exact h1.clm_apply continuousAt_const
  obtain ⟨m, hm, hmk⟩ : ∃ m, 0 < m ∧ w u₀ ^ 2 + 2 * m = k u₀ :=
    ⟨(k u₀ - w u₀ ^ 2) / 2, half_pos (sub_pos.2 h0), by ring⟩
  have hev : ∀ᶠ u in 𝓝 u₀, (ContDiffAt ℝ ∞ k u ∧ ContDiffAt ℝ ∞ w u) ∧
      w u ^ 2 < w u₀ ^ 2 + m ∧ -C < deriv k u ∧ deriv k u < 0 :=
    (hk.and hw).and (((hw.self_of_nhds.continuousAt.pow 2).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hm))).and
      ((hdc.eventually (lt_mem_nhds (by linarith))).and (hdc.eventually (gt_mem_nhds hd))))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set η := min r (m / C) / 2
  have hq : 0 < m / C := div_pos hm hC
  have hη : 0 < η := by positivity
  have hlt : η < min r (m / C) := half_lt_self (by positivity)
  have hηr : η < r := hlt.trans_le (min_le_left _ _)
  have hηm : C * η < m := (lt_div_iff₀' hC).1 (hlt.trans_le (min_le_right _ _))
  have hηk : η < k u₀ / C := (lt_div_iff₀' hC).2 (by linarith [sq_nonneg (w u₀)])
  have hab : u₀ + η / 2 < u₀ + η := by linarith
  set s := step (u₀ + η / 2) (u₀ + η)
  set l : ℝ → ℝ := fun u => k u₀ - C * (u - u₀)
  have hball : ∀ u ∈ Icc u₀ (u₀ + η), u ∈ Metric.ball u₀ r := fun u hu => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  have hl : ∀ u, HasDerivAt l (-C) u := fun u => by
    simpa using (((hasDerivAt_id u).sub_const u₀).const_mul C).const_sub (k u₀)
  have hls : ContDiff ℝ ∞ l := by fun_prop
  have hkl : ∀ u ∈ Icc u₀ (u₀ + η), l u ≤ k u := fun u hu => by
    have h1 := (convex_Icc u₀ (u₀ + η)).mul_sub_le_image_sub_of_le_deriv (f := k) (C := -C)
      (fun v hv => (h v (hball v hv)).1.1.continuousAt.continuousWithinAt)
      (fun v hv => ((h v (hball v (interior_subset hv))).1.1.differentiableAt
        (by simp)).differentiableWithinAt)
      (fun v hv => (h v (hball v (interior_subset hv))).2.2.1.le) u₀ ⟨le_rfl, by linarith⟩ u hu
      hu.1
    simp only [l]
    linarith
  have hfar : ∀ u, u₀ + η ≤ u → k u + s u * (l u - k u) = l u ∧ (1 - s u) * w u = 0 :=
    fun u hu => by
      rw [show s u = 1 from step_of_ge hab hu]
      constructor <;> ring
  have hfar' : ∀ u, u₀ + η < u →
      ∀ᶠ v in 𝓝 u, k v + s v * (l v - k v) = l v ∧ (1 - s v) * w v = 0 := fun u hu =>
    (lt_mem_nhds hu).mono fun v hv => hfar v hv.le
  have hlU : ∀ u, l u = C * (u₀ + k u₀ / C - u) := fun u => by
    simp only [l]
    field_simp
    ring
  have hnear : ∀ᶠ u in 𝓝 u₀, k u + s u * (l u - k u) = k u ∧ (1 - s u) * w u = w u := by
    filter_upwards [gt_mem_nhds (show u₀ < u₀ + η / 2 by linarith)] with u hu
    rw [show s u = 0 from step_of_le hab hu.le]
    constructor <;> ring
  have hsm : ∀ u, u₀ ≤ u → ContDiffAt ℝ ∞ (fun u => k u + s u * (l u - k u)) u ∧
      ContDiffAt ℝ ∞ (fun u => (1 - s u) * w u) u ∧
      deriv (fun u => k u + s u * (l u - k u)) u < 0 := fun u hu => by
    rcases le_or_gt u (u₀ + η) with hu' | hu'
    · obtain ⟨⟨hku, hwu⟩, -, h1, h2⟩ := h u (hball u ⟨hu, hu'⟩)
      have hs : ContDiff ℝ ∞ s := contDiff_step _ _
      refine ⟨hku.add (hs.contDiffAt.mul (hls.contDiffAt.sub hku)),
        (contDiffAt_const.sub hs.contDiffAt).mul hwu, ?_⟩
      have hk' := (hku.differentiableAt (by simp)).hasDerivAt
      have hs' := (hs.differentiable (by simp) u).hasDerivAt
      have h6 : HasDerivAt (fun u => k u + s u * (l u - k u))
          (deriv k u + (deriv s u * (l u - k u) + s u * (-C - deriv k u))) u :=
        hk'.add (hs'.mul ((hl u).sub hk'))
      rw [h6.deriv]
      have h3 : 0 ≤ deriv s u := deriv_step_nonneg hab u
      have h4 : 0 ≤ s u := step_nonneg _ _ _
      have h7 := mul_nonneg h3 (sub_nonneg.2 (hkl u ⟨hu, hu'⟩))
      have h8 := mul_nonneg h4 (by linarith : 0 ≤ C + deriv k u)
      linarith
    · have h1 : (fun u => k u + s u * (l u - k u)) =ᶠ[𝓝 u] l :=
        (hfar' u hu').mono fun v hv => hv.1
      have h2 : (fun u => (1 - s u) * w u) =ᶠ[𝓝 u] fun _ => 0 :=
        (hfar' u hu').mono fun v hv => hv.2
      refine ⟨hls.contDiffAt.congr_of_eventuallyEq h1,
        contDiffAt_const.congr_of_eventuallyEq h2, ?_⟩
      rw [h1.deriv_eq, (hl u).deriv]
      linarith
  refine ⟨fun u => k u + s u * (l u - k u), fun u => (1 - s u) * w u, u₀ + k u₀ / C, C,
    by linarith, hC, hnear, fun u hu => ⟨?_, (hsm u hu).2.2⟩, fun u hu => ?_, ?_⟩
  · rcases hu.eq_or_lt with rfl | hu
    · filter_upwards [hnear.eventually_nhds, hk, hw] with v hv h1 h2
      exact ⟨h1.congr_of_eventuallyEq (hv.mono fun _ h => h.1),
        h2.congr_of_eventuallyEq (hv.mono fun _ h => h.2)⟩
    · exact (lt_mem_nhds hu).mono fun v hv => ⟨(hsm v hv.le).1, (hsm v hv.le).2.1⟩
  · show ((1 - s u) * w u) ^ 2 < k u + s u * (l u - k u)
    rcases le_or_gt u (u₀ + η) with hu' | hu'
    · have h1 := hkl u ⟨hu.1, hu'⟩
      have h2 := (h u (hball u ⟨hu.1, hu'⟩)).2.1
      have h3 : 0 ≤ 1 - s u := sub_nonneg.2 (step_le_one _ _ _)
      have h4 : 1 - s u ≤ 1 := sub_le_self _ (step_nonneg _ _ _)
      have h5 : w u₀ ^ 2 + m < l u := by
        have := mul_le_mul_of_nonneg_left (show u - u₀ ≤ η by linarith) hC.le
        show _ < k u₀ - C * (u - u₀)
        linarith
      have h6 : ((1 - s u) * w u) ^ 2 ≤ w u ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h3 h4)
      have h7 := mul_nonneg h3 (sub_nonneg.2 h1)
      linarith
    · rw [(hfar u hu'.le).1, (hfar u hu'.le).2, hlU, zero_pow two_ne_zero]
      exact mul_pos hC (sub_pos.2 hu.2)
  · filter_upwards [hfar' (u₀ + k u₀ / C) (by linarith)] with u hu
    exact ⟨hu.1.trans (hlU u), hu.2⟩

end StatementNotions.OpenModuli

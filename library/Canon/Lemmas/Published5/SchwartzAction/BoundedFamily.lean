import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Holomorphic families of bounded functions

A family of bounded continuous functions that depends holomorphically on a complex parameter at
every point, and is locally bounded, is holomorphic for the supremum norm.

## Main results

* `BoundedContinuousFunction.differentiableOn_of_apply`
* `BoundedContinuousFunction.exists_differentiableOn`
-/

open Metric Filter Topology
open scoped BoundedContinuousFunction Real

namespace BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X]

/-- A locally bounded family of bounded continuous functions that is holomorphic at every point is
holomorphic. -/
theorem differentiableOn_of_apply {U : Set ℂ} (hU : IsOpen U) {f : ℂ → X →ᵇ ℂ}
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U)
    (hb : ∀ z ∈ U, ∃ C, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ C) : DifferentiableOn ℂ f U := by
  intro c hc
  obtain ⟨C, hC⟩ := hb c hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and (hU.mem_nhds hc))
  have hr2 : 0 < r / 4 := by linarith
  -- the family is Lipschitz near the point
  have hderiv : ∀ x, ∀ z ∈ ball c (r / 2), ‖deriv (fun z => f z x) z‖ ≤ C / (r / 4) := by
    intro x z hz
    have hsub : closedBall z (r / 4) ⊆ ball c r := fun w hw => by
      rw [mem_closedBall] at hw
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle w z c]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 ?_ fun w hw =>
      ((f w).norm_coe_le_norm x).trans (hball w (hsub (sphere_subset_closedBall hw))).1
    exact DifferentiableOn.diffContOnCl (((hd x).mono fun w hw => (hball w hw).2).mono
      (closure_ball_subset_closedBall.trans hsub))
  have hlip : ∀ z ∈ ball c (r / 2), ∀ w ∈ ball c (r / 2), ‖f w - f z‖ ≤ C / (r / 4) * ‖w - z‖ := by
    intro z hz w hw
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hball c (mem_ball_self hr)).1
    refine (norm_le (by positivity)).2 fun x => ?_
    refine (convex_ball c (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun y hy => ?_)
      (hderiv x) hz hw
    exact ((hd x).differentiableAt (hU.mem_nhds (hball y (ball_subset_ball (by linarith) hy)).2))
  have hcont : ContinuousOn f (ball c (r / 2)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (C / (r / 4)).toNNReal)
      fun z hz w hw => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    refine (hlip w hw z hz).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (norm_nonneg _))
  -- Cauchy's formula
  lift r / 4 to NNReal using hr2.le with R hR
  have hsub : closedBall c R ⊆ ball c (r / 2) := closedBall_subset_ball (by rw [hR]; linarith)
  have hint : CircleIntegrable f c R :=
    (hcont.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable R.2
  have h := (hasFPowerSeriesOn_cauchy_integral hint (by exact_mod_cast hr2)).analyticAt
  refine (h.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds c hr2] with z hz
  refine BoundedContinuousFunction.ext fun x => ?_
  have h1 := DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (f := fun z => f z x) (R := R) (c := c) (w := z) (DifferentiableOn.diffContOnCl
      ((hd x).mono fun w hw => (hball w (ball_subset_ball (by linarith)
        (hsub (closure_ball_subset_closedBall hw)))).2)) hz
  have hz' : ContinuousOn (fun w => (w - z)⁻¹) (sphere c |(R : ℝ)|) := by
    rw [NNReal.abs_eq]
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h => ?_
    have hwz : w = z := sub_eq_zero.1 h
    exact (mem_ball.1 hz).ne (hwz ▸ hw)
  have h2 := (evalCLM ℂ x).intervalIntegral_comp_comm
    (CircleIntegrable.out (hint.continuousOn_smul hz'))
  rw [← h1]
  change _ = evalCLM ℂ x ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(c, R), (w - z)⁻¹ • f w)
  rw [map_smul]
  exact congrArg ((2 * π * Complex.I : ℂ)⁻¹ • ·) h2

/-- A locally bounded family of continuous functions that is holomorphic at every point is a
holomorphic family of bounded continuous functions. -/
theorem exists_differentiableOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → X → ℂ}
    (hc : ∀ z ∈ U, Continuous (g z)) (hd : ∀ x, DifferentiableOn ℂ (fun z => g z x) U)
    (hb : ∀ z ∈ U, ∃ C, ∀ᶠ w in 𝓝 z, ∀ x, ‖g w x‖ ≤ C) :
    ∃ f : ℂ → X →ᵇ ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, ∀ x, f z x = g z x := by
  have hex : ∀ z, ∃ f : X →ᵇ ℂ, z ∈ U → ∀ x, f x = g z x := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨C, hC⟩ := hb z hz
      exact ⟨ofNormedAddCommGroup (g z) (hc z hz) C hC.self_of_nhds, fun _ _ => rfl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using hex
  refine ⟨f, differentiableOn_of_apply hU (fun x => (hd x).congr fun z hz => hf z hz x)
    fun z hz => ?_, hf⟩
  obtain ⟨C, hC⟩ := hb z hz
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, hU.mem_nhds hz] with w hw hwU
  exact (norm_le (le_max_right _ _)).2 fun x => (hf w hwU x ▸ hw x).trans (le_max_left _ _)

/-- The translates of a bounded holomorphic function on a strip around the real line are a
holomorphic family of bounded functions on the line. -/
theorem exists_differentiableOn_translate {Y C : ℝ} {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h {z | |z.im| < Y}) (hb : ∀ z : ℂ, |z.im| < Y → ‖h z‖ ≤ C) :
    ∃ f : ℂ → ℝ →ᵇ ℂ, DifferentiableOn ℂ f {z | |z.im| < Y} ∧
      ∀ w : ℂ, |w.im| < Y → ∀ x : ℝ, f w x = h (x + w) := by
  have hU : IsOpen {z : ℂ | |z.im| < Y} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine exists_differentiableOn hU (g := fun w (x : ℝ) => h (x + w)) (fun w hw => ?_)
    (fun x => ?_)
    fun w hw => ⟨C, ?_⟩
  · exact hd.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using hw
  · exact hd.comp (by fun_prop) fun w hw => by simpa using hw
  · filter_upwards [hU.mem_nhds hw] with v hv x
    exact hb _ (by simpa using hv)

end BoundedContinuousFunction

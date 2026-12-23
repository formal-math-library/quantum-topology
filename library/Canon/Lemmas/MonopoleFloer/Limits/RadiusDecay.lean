/-
The radii of trajectories decay with their rates.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic

/-!
# The decay of the radius

The radius of a trajectory on the blow-up solves a linear equation whose coefficient is the rate.
So bounds for the rate compare the integral of the squared radius during one second with that during
the next one.

## Main results

* `MonopoleFloer.IsTrajectoryOn.hasDerivAt_radius`: the equation for the radius.
* `MonopoleFloer.integral_sq_le_of_rate_le`: **small rates keep the radius**.
* `MonopoleFloer.integral_sq_le_of_le_rate`: **large rates reduce the radius**.
-/

open scoped ContDiff Manifold
open MeasureTheory FurtherProofs.MonopoleKnot Set

noncomputable section

namespace MonopoleFloer

/-- A function that decays at most with the rate `L`. -/
theorem le_exp_mul_of_rate_le {f r : ℝ → ℝ} {a b L : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (-(r t * f t)) t) (h0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hr : ∀ t ∈ Icc a b, r t ≤ L) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    f s ≤ Real.exp (L * (t - s)) * f t := by
  have h1 (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun x => Real.exp (L * x) * f x)
      (Real.exp (L * x) * ((L - r x) * f x)) x :=
    ((((hasDerivAt_id x).const_mul L).exp).mul (hf x hx)).congr_deriv (by simp; ring)
  have h2 : MonotoneOn (fun x => Real.exp (L * x) * f x) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx := interior_subset hx
    rw [(h1 x hx).deriv]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 (hr x hx)) (h0 x hx))
  have h3 := mul_le_mul_of_nonneg_left (h2 ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst)
    (Real.exp_pos (-(L * s))).le
  simp only [← mul_assoc, ← Real.exp_add] at h3
  rw [neg_add_cancel, Real.exp_zero, one_mul] at h3
  exact h3.trans_eq (by ring_nf)

section Calculus

variable {f r : ℝ → ℝ} {a L : ℝ} (hf : ∀ t ∈ Icc a (a + 2), HasDerivAt f (-(r t * f t)) t)
  (h0 : ∀ t ∈ Icc a (a + 2), 0 ≤ f t)
include hf h0

/-- **Small rates**: the integral during one second is bounded by that during the next one. -/
theorem integral_sq_le_of_rate_le (hr : ∀ t ∈ Icc a (a + 2), r t ≤ L) :
    ∫ t in a..a + 1, f t ^ 2 ≤ Real.exp (2 * L) * ∫ t in a + 1..a + 2, f t ^ 2 := by
  have h1 : ContinuousOn f (Icc a (a + 2)) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h2 : ∫ t in a + 1..a + 2, f t ^ 2 = ∫ t in a..a + 1, f (t + 1) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => f t ^ 2)]
    norm_num [add_assoc]
  rw [h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht => ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ((h1.mono ?_).pow 2)
    exact Icc_subset_Icc_right (by linarith)
  · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) (continuousOn_const.mul
      ((h1.comp (by fun_prop) fun t ht => ?_).pow 2))
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h3 := le_exp_mul_of_rate_le hf h0 hr ht.1 (t := t + 1) (by linarith) (by linarith [ht.2])
    refine (pow_le_pow_left₀ (h0 t ⟨ht.1, by linarith [ht.2]⟩) h3 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring

/-- **Large rates**: the integral during one second is bounded by that during the one before. -/
theorem integral_sq_le_of_le_rate (hr : ∀ t ∈ Icc a (a + 2), L ≤ r t) :
    ∫ t in a + 1..a + 2, f t ^ 2 ≤ Real.exp (-(2 * L)) * ∫ t in a..a + 1, f t ^ 2 := by
  have h1 := integral_sq_le_of_rate_le (f := fun t => f (-t)) (r := fun t => -r (-t))
    (a := -(a + 2)) (L := -L) (fun t ht => ?_)
    (fun t ht => h0 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    fun t ht => neg_le_neg (hr _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · rw [intervalIntegral.integral_comp_neg fun t => f t ^ 2,
      intervalIntegral.integral_comp_neg fun t => f t ^ 2] at h1
    convert h1 using 2 <;> ring_nf
  · exact ((hf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t
      (hasDerivAt_neg t)).congr_deriv (by simp)

end Calculus

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The radius decays with the rate. -/
theorem IsTrajectoryOn.hasDerivAt_radius {q : ℝ → Field Y → Field Y} {J : Set ℝ} {γ : ℝ → BlownUp Y}
    (h : IsTrajectoryOn he u q J γ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => (γ s).radius) (-(rate he u (q t) (γ t) * (γ t).radius)) t :=
  (h.isSmoothTangentPath.2.differentiable (by simp) t).hasDerivAt.congr_deriv
    (congrArg (fun v : Tangent Y => v.2.1) (h.tangentTimeDeriv_eq t ht))

end MonopoleFloer

/-
Orders of functions and integrals of differentials in the plane.
-/
import Canon.Lemmas.TopologicalRecursion.Existence
import Mathlib.Analysis.Meromorphic.Order

/-!
# Zeros and integrals in the plane

## Main results

* `EynardOrantin.meromorphicOrderAt_pos_iff`: an analytic function has positive order where it
  vanishes.
* `EynardOrantin.eventually_valueDiff_kernel`: an integral of the Bergman kernel.
-/

noncomputable section

namespace EynardOrantin

open Filter TopologicalRecursion
open scoped Topology

/-- An analytic function has positive order where it vanishes. -/
theorem meromorphicOrderAt_pos_iff {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    0 < meromorphicOrderAt f a ↔ f a = 0 := by
  rw [← hf.analyticOrderAt_ne_zero, hf.meromorphicOrderAt_eq]
  generalize analyticOrderAt f a = n
  cases n with
  | top => simp
  | coe n => simp [Nat.pos_iff_ne_zero]

/-- The integral of `du / (p - u)²` near a point other than `p`. -/
theorem eventually_valueDiff_kernel {a p : ℂ} (hp : p ≠ a) {B : ℂ → ℂ}
    (hB : ∀ u, u ≠ p → B u = 1 / (p - u) ^ 2) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (a, a), valueDiff B x.1 x.2 = 1 / (p - x.1) - 1 / (p - x.2) := by
  have hr : 0 < dist p a := dist_pos.2 hp
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds a hr) (Metric.ball_mem_nhds a hr)] with x hx
  obtain ⟨z, w⟩ := x
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w + (t : ℂ) * (z - w) ≠ p := by
    intro t ht e
    rw [Set.uIcc_of_le zero_le_one] at ht
    have := (convex_ball a (dist p a)).add_smul_sub_mem hx.2 hx.1 ht
    rw [Complex.real_smul, e] at this
    exact (Metric.mem_ball.1 this).false
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => (p - (w + (t : ℂ) * (z - w)))⁻¹)
      ((z - w) * B (w + (t : ℂ) * (z - w))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => p - (w + (t : ℂ) * (z - w))) (-(1 * (z - w))) t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w).const_sub p
    rw [hB _ (hmem t ht)]
    refine (h1.inv (sub_ne_zero.2 (hmem t ht).symm)).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t : ℝ => (z - w) * B (w + (t : ℂ) * (z - w))) (Set.uIcc 0 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ => (z - w) * (1 / (p - (w + (t : ℂ) * (z - w))) ^ 2))
      ?_ fun t ht => by rw [hB _ (hmem t ht)]
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun t ht => ?_)
    exact pow_ne_zero 2 (sub_ne_zero.2 (hmem t ht).symm)
  rw [valueDiff, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

end EynardOrantin

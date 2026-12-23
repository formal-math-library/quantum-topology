/-
Smooth lifts of circle-valued maps.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Real lifts of circle-valued maps on a vector space

## Main results

* `Circle.exists_contDiff_lift`: smooth circle-valued maps on a vector space have smooth lifts.
* `Circle.lift_add_eq`: a lift of a map with a period grows by a constant along the period.
-/

open Filter
open scoped ContDiff Topology Real

namespace Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth circle-valued maps on a vector space have smooth real lifts.** -/
theorem exists_contDiff_lift {c : E → Circle} (hc : ContDiff ℝ ∞ fun x => (c x : ℂ)) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x, exp (φ x) = c x := by
  have hcc : Continuous c := continuous_induced_rng.2 hc.continuous
  obtain ⟨r, hr⟩ := exp_surjective (c 0)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨c, hcc⟩ : C(E, Circle)) 0 r hr
  have hφ' : ∀ x, exp (φ x) = c x := congrFun hφ
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun x₀ => ?_, hφ'⟩
  have hlog : ContDiffAt ℝ ∞
      (fun x => φ x₀ + (Complex.log ((c x : ℂ) * ((c x₀ : ℂ))⁻¹)).im) x₀ := by
    have h2 : ContDiffAt ℝ ∞ (fun x => Complex.log ((c x : ℂ) * ((c x₀ : ℂ))⁻¹)) x₀ := by
      refine ContDiffAt.comp x₀ ((Complex.contDiffAt_log ?_).restrict_scalars ℝ)
        (hc.contDiffAt.mul contDiffAt_const)
      rw [mul_inv_cancel₀ (coe_ne_zero _)]
      exact Complex.one_mem_slitPlane
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp x₀ h2)
  refine hlog.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ x in 𝓝 x₀, |φ x - φ x₀| < π := by
    have : ContinuousAt (fun x => |φ x - φ x₀|) x₀ := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [hnear] with x hx
  rw [Complex.log_im, ← coe_inv, ← coe_mul, ← hφ' x, ← hφ' x₀, ← exp_neg, ← exp_add,
    arg_exp (by linarith [(abs_lt.1 hx).1]) (by linarith [(abs_lt.1 hx).2])]
  ring

/-- A real lift of a map to the circle that has a period grows by a constant along it. -/
theorem lift_add_eq {φ : E → ℝ} (hφ : Continuous φ) {v : E}
    (h : ∀ x, exp (φ (x + v)) = exp (φ x)) (x : E) : φ (x + v) = φ x + (φ v - φ 0) := by
  have h2 : (fun y => φ (y + v) - (φ v - φ 0)) = φ := by
    refine isCoveringMap_exp.eq_of_comp_eq (by fun_prop) hφ (funext fun y => ?_) 0 (by simp)
    have h0 := h 0
    rw [zero_add] at h0
    simp only [Function.comp_apply]
    rw [exp_sub, exp_sub, h y, h0, div_self', div_one]
  linarith [congrFun h2 x]

end Circle

/-
A change of parameter of an interval with one derivative.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A change of parameter with one derivative and not two

The map `t ↦ (t + t |t|) / 2` is an increasing bijection of `[-1, 1]` with a continuous derivative
that vanishes nowhere, and has no second derivative at `0`.
-/

open Set Filter Topology

namespace WRT.OnceDifferentiable

/-- The derivative of the change of parameter is `1 / 2 + |t|`. -/
theorem hasDerivAt_param (t : ℝ) :
    HasDerivAt (fun t : ℝ => (t + t * |t|) / 2) (1 / 2 + |t|) t := by
  have h : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ((hasDerivAt_id t).mul (hasDerivAt_abs_neg ht)).congr_deriv ?_
      simp only [id_eq, abs_of_neg ht]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [inv_mul_cancel_left₀ (show t ≠ 0 from ht)]
    · refine ((hasDerivAt_id t).mul (hasDerivAt_abs_pos ht)).congr_deriv ?_
      simp only [id_eq, abs_of_pos ht]
      ring
  exact (((hasDerivAt_id t).add h).div_const 2).congr_deriv (by ring)

/-- The change of parameter has a continuous derivative. -/
theorem contDiff_param : ContDiff ℝ 1 fun t : ℝ => (t + t * |t|) / 2 := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_param t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_param t).deriv]
  fun_prop

/-- The change of parameter is increasing. -/
theorem strictMono_param : StrictMono fun t : ℝ => (t + t * |t|) / 2 :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_param t).deriv]
    positivity

/-- The change of parameter maps `[-1, 1]` to itself. -/
theorem mapsTo_param : MapsTo (fun t : ℝ => (t + t * |t|) / 2) (Icc (-1) 1) (Icc (-1) 1) :=
  fun t ht => ⟨by simpa using strictMono_param.monotone ht.1,
    by simpa using strictMono_param.monotone ht.2⟩

/-- A function with non-zero derivative at `0` has no second derivative there after the change of
parameter. -/
theorem not_contDiffAt_comp_param {G : ℝ → ℝ} (hG : ContDiffAt ℝ 2 G 0) (h0 : deriv G 0 ≠ 0) :
    ¬ ContDiffAt ℝ 2 (fun t : ℝ => G ((t + t * |t|) / 2)) 0 := by
  intro h
  set φ : ℝ → ℝ := fun t => (t + t * |t|) / 2
  have φ0 : φ 0 = 0 := by simp [φ]
  have hd : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f 0 → DifferentiableAt ℝ (deriv f) 0 := fun f hf =>
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const 1)
  have hφ := (hasDerivAt_param 0).continuousAt.tendsto
  have hcomp : DifferentiableAt ℝ (deriv G ∘ φ) 0 :=
    DifferentiableAt.comp (0 : ℝ) (by rw [φ0]; exact hd G hG) (hasDerivAt_param 0).differentiableAt
  have hne : (deriv G ∘ φ) 0 ≠ 0 := by simpa [φ0] using h0
  refine not_differentiableAt_abs_zero
    ((((hd _ h).div hcomp hne).sub_const (1 / 2)).congr_of_eventuallyEq ?_)
  filter_upwards [hφ.eventually (φ0.symm ▸ hG.eventually (by simp)),
    hcomp.continuousAt.eventually_ne hne] with t ht hn
  have := ((ht.differentiableAt (by norm_num)).hasDerivAt.comp t (hasDerivAt_param t)).deriv
  show |t| = deriv (G ∘ φ) t / (deriv G ∘ φ) t - 1 / 2
  rw [show deriv (G ∘ φ) t = (deriv G ∘ φ) t * (1 / 2 + |t|) from this, mul_div_cancel_left₀ _ hn]
  ring

end WRT.OnceDifferentiable

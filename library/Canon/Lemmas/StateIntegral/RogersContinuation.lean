/-
The Rogers dilogarithm as a function of the logarithm of its argument.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.StateIntegral.Dilogarithm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# The Rogers dilogarithm on the sheets of the logarithm

As a function of the logarithm of its argument the Rogers dilogarithm is analytic off the preimage
of the ray `[1, ∞)`.  So its values for all choices of the logarithm are the analytic continuation
of the values for the principal one.

## Main result

* `Complex.eqOn_rogersDilogAt_iff`
-/

open Set Topology

namespace Complex

/-- The logarithms of the numbers off the ray `[1, ∞)` form a connected set. -/
theorem isPreconnected_setOf_one_sub_exp : IsPreconnected {l : ℂ | 1 - exp l ∈ slitPlane} := by
  have hU : {l : ℂ | l.re < 0} ⊆ {l : ℂ | 1 - exp l ∈ slitPlane} := fun l hl =>
    Or.inl (by
      rw [sub_re, one_re, sub_pos]
      exact (re_le_norm _).trans_lt (by rw [norm_exp]; exact Real.exp_lt_one_iff.2 hl))
  refine isPreconnected_of_forall (-1) fun l hl => ?_
  refine ⟨{l : ℂ | l.re < 0} ∪ segment ℝ l (l - (|l.re| + 1 : ℝ)), union_subset hU ?_,
    Or.inl (by simp), Or.inr (left_mem_segment ℝ _ _), ?_⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have h := starConvex_one_slitPlane hl (a := 1 - Real.exp (-(b * (|l.re| + 1))))
      (b := Real.exp (-(b * (|l.re| + 1))))
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) (Real.exp_pos _).le
      (by ring)
    obtain rfl : a = 1 - b := by linarith
    change 1 - exp _ ∈ slitPlane
    convert h using 1
    have : (1 - b) • l + b • (l - (|l.re| + 1 : ℝ)) = l + ((-(b * (|l.re| + 1)) : ℝ) : ℂ) := by
      simp only [real_smul]
      push_cast
      ring
    rw [this, exp_add, ← ofReal_exp]
    simp only [real_smul]
    push_cast
    ring
  · exact (convex_halfSpace_re_lt 0).isPreconnected.union (l - (|l.re| + 1 : ℝ))
      (by simp; linarith [le_abs_self l.re]) (right_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected

/-- **The Rogers dilogarithm on the sheets of the logarithm.**  A function of the logarithm which is
analytic off the preimage of the ray `[1, ∞)` is the Rogers dilogarithm if and only if it has the
values `Li₂(z) + log z log (1 - z) / 2 - π ^ 2 / 6` at the principal logarithms of the numbers `z`
near a point `z₀` outside the rays `(-∞, 0]` and `[1, ∞)`. -/
theorem eqOn_rogersDilogAt_iff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {l | 1 - exp l ∈ slitPlane})
    {z₀ : ℂ} (h₀ : z₀ ∈ slitPlane) (h₁ : 1 - z₀ ∈ slitPlane) :
    EqOn f (fun l => rogersDilogAt (exp l) l) {l | 1 - exp l ∈ slitPlane} ↔
      ∀ᶠ z in 𝓝 z₀, f (log z) = dilog z + log z * log (1 - z) / 2 - (Real.pi : ℂ) ^ 2 / 6 := by
  have hS : IsOpen {l : ℂ | 1 - exp l ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub continuous_exp)
  have hg : DifferentiableOn ℂ (fun l => rogersDilogAt (exp l) l) {l | 1 - exp l ∈ slitPlane} :=
    fun l hl => ((((differentiableAt_dilog hl).comp l differentiableAt_exp).add
      ((differentiableAt_id.const_mul (1 / 2)).mul
        ((differentiableAt_exp.const_sub 1).clog hl))).sub_const _).differentiableWithinAt
  have e₀ : exp (log z₀) = z₀ := exp_log (slitPlane_ne_zero h₀)
  have hz (z : ℂ) : dilog z + log z * log (1 - z) / 2 - (Real.pi : ℂ) ^ 2 / 6 =
      rogersDilogAt z (log z) := by
    rw [rogersDilogAt]
    ring
  simp only [hz]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [isOpen_slitPlane.mem_nhds h₀,
      (isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds h₁] with z h2 h3
    have e : exp (log z) = z := exp_log (slitPlane_ne_zero h2)
    simpa only [e] using h (show 1 - exp (log z) ∈ slitPlane from e.symm ▸ h3)
  · refine (hf.analyticOnNhd hS).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hS)
      isPreconnected_setOf_one_sub_exp (z₀ := log z₀) (show _ ∈ slitPlane by rwa [e₀]) ?_
    have h2 : ∀ᶠ l in 𝓝 (log z₀), f (log (exp l)) = rogersDilogAt (exp l) (log (exp l)) :=
      (continuous_exp.tendsto' _ _ e₀).eventually h
    filter_upwards [h2, continuous_im.continuousAt.eventually (lt_mem_nhds (neg_pi_lt_log_im z₀)),
      continuous_im.continuousAt.eventually (gt_mem_nhds ((log_im_le_pi z₀).lt_of_ne fun h =>
        (mem_slitPlane_iff_arg.1 h₀).1 (by rwa [log_im] at h)))] with l h3 h4 h5
    rwa [log_exp h4 h5.le] at h3

end Complex

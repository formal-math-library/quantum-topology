/-
The norm of solutions of the curvature equation.
-/
import Canon.Lemmas.Analysis.LaplacianAlong
import Canon.Lemmas.Analysis.LaplacianBarrier
import Canon.Lemmas.Analysis.LaplacianProduct
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The norm of solutions

Let `P` be a holomorphic function of two variables, and let the real function `f` satisfy the
curvature equation `Δ f = κ (|P|² exp (2 f) - 1)` on a ball. If `|P|² exp (2 f)` is bounded there,
then it is at the centre at most one, up to an exponentially small error.

## Main result

* `SeibergWitten.VortexEnd.exists_norm_sq_mul_exp_le`: the bound.
-/

open Filter InnerProductSpace Laplacian Metric Topology WithLp
open scoped ContDiff

namespace SeibergWitten.VortexEnd

variable {κ : ℝ}

/-- The logarithm of the absolute value of a holomorphic function of two variables is harmonic. -/
theorem exists_laplacian_eq_zero {P : ℂ × ℂ → ℂ} {q : WithLp 2 (ℂ × ℂ)}
    (hP : AnalyticAt ℂ P (ofLp q)) (h0 : P (ofLp q) ≠ 0) :
    ∃ k : WithLp 2 (ℂ × ℂ) → ℝ, ContDiff ℝ 2 k ∧ Δ k q = 0 ∧
      ∀ᶠ p in 𝓝 q, ‖P (ofLp p)‖ = Real.exp (k p) := by
  have h1 : ∀ᶠ p in 𝓝 (ofLp q), P p ≠ 0 ∧ ContDiffAt ℝ ∞ (fun p => Real.log ‖P p‖) p := by
    filter_upwards [hP.continuousAt.eventually_ne h0, hP.eventually_analyticAt] with p hp hPp
    exact ⟨hp, ((hPp.contDiffAt.restrict_scalars ℝ).norm ℝ hp).log (norm_ne_zero_iff.2 hp)⟩
  obtain ⟨k, hk, hkP⟩ :=
    Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (h1.mono fun p hp => hp.2)
  refine ⟨fun p => k (ofLp p), contDiff_infty.1 (hk.comp contDiff_ofLp) 2, ?_, ?_⟩
  · rw [LaplacianDecay.laplacian_prod (contDiff_infty.1 hk 2)]
    have h2 : (fun y => k (y, q.snd)) =ᶠ[𝓝 q.fst] fun y => Real.log ‖P (y, q.snd)‖ :=
      (by fun_prop : ContinuousAt (fun y : ℂ => (y, q.snd)) q.fst).eventually hkP
    have h3 : (fun y => k (q.fst, y)) =ᶠ[𝓝 q.snd] fun y => Real.log ‖P (q.fst, y)‖ :=
      (by fun_prop : ContinuousAt (fun y : ℂ => (q.fst, y)) q.snd).eventually hkP
    rw [(laplacian_congr_nhds h2).eq_of_nhds, (laplacian_congr_nhds h3).eq_of_nhds]
    have h4 := (AnalyticAt.harmonicAt_log_norm hP.curry_left h0).2.eq_of_nhds
    have h5 := (AnalyticAt.harmonicAt_log_norm hP.curry_right h0).2.eq_of_nhds
    exact (congrArg₂ (· + ·) h4 h5).trans (add_zero 0)
  · filter_upwards [(prod_continuous_ofLp 2 ℂ ℂ).continuousAt.eventually hkP,
      (prod_continuous_ofLp 2 ℂ ℂ).continuousAt.eventually h1] with p hp hp1
    rw [hp, Real.exp_log (norm_pos_iff.2 hp1.1)]

/-- **The norm of a solution** is at the centre of a large ball nearly at most one. -/
theorem exists_norm_sq_mul_exp_le (hκ : 0 < κ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ {P : ℂ × ℂ → ℂ} {f : WithLp 2 (ℂ × ℂ) → ℝ} {x : WithLp 2 (ℂ × ℂ)} {R M : ℝ}, ContDiff ℝ ∞ f →
      0 < R → 0 ≤ M → (∀ q ∈ closedBall x R, AnalyticAt ℂ P (ofLp q) ∧
        Δ f q = κ * (‖P (ofLp q)‖ ^ 2 * Real.exp (2 * f q) - 1) ∧
          ‖P (ofLp q)‖ ^ 2 * Real.exp (2 * f q) ≤ M) →
        ‖P (ofLp x)‖ ^ 2 * Real.exp (2 * f x) ≤ 1 + C * (M * Real.exp (-(c * R))) := by
  obtain ⟨c, C, hc, hC, h⟩ := LaplacianDecay.exists_le_of_barrier (WithLp 2 (ℂ × ℂ))
    (max 1 (2 * κ)⁻¹)
  refine ⟨c, C, hc, hC, fun {P f x R M} hf hR hM hP => ?_⟩
  have h1 := h (b := fun _ => max 1 (2 * κ)⁻¹) (m := fun _ => 2 * κ) (x₀ := x) (η := 0) (M := M)
    (u := fun q => ‖P (ofLp q)‖ ^ 2 * Real.exp (2 * f q) - 1) contDiff_const
    (fun q => ⟨le_max_left _ _, le_rfl, by simp⟩) (fun q => ⟨by positivity, ?_⟩) hR hM le_rfl
    (fun q hq => ⟨?_, by linarith [(hP q hq).2.2]⟩) fun q hq hq0 => ?_
  · rw [zero_add] at h1
    linarith
  · rw [show Δ (fun _ : WithLp 2 (ℂ × ℂ) => max 1 (2 * κ)⁻¹) q = 0 from congrFun laplacian_const q,
      sub_zero, ← mul_inv_cancel₀ (mul_pos two_pos hκ).ne']
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · have h2 : ContDiffAt ℝ 2 P (ofLp q) := (hP q hq).1.contDiffAt.restrict_scalars ℝ
    exact (((h2.comp q contDiff_ofLp.contDiffAt).norm_sq ℝ).mul
      (contDiffAt_const.mul (contDiff_infty.1 hf 2).contDiffAt).exp).sub contDiffAt_const
  · obtain ⟨h2, h3, h4⟩ := hP q (ball_subset_closedBall hq)
    have h5 : P (ofLp q) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hq0
      norm_num at hq0
    obtain ⟨k, hk, hk0, hkP⟩ := exists_laplacian_eq_zero h2 h5
    have h6 : (fun q => ‖P (ofLp q)‖ ^ 2 * Real.exp (2 * f q) - 1) =ᶠ[𝓝 q]
        fun q => Real.exp ((2 : ℝ) • (k q + f q)) - 1 := by
      filter_upwards [hkP] with p hp
      rw [hp, ← Real.exp_nat_mul, ← Real.exp_add, smul_eq_mul, mul_add]
      norm_num
    have h7 : ContDiff ℝ 2 fun q => k q + f q := hk.add (contDiff_infty.1 hf 2)
    have h8 : Δ (fun q => Real.exp ((2 : ℝ) • (k q + f q)) - 1) q =
        Δ (fun q => Real.exp ((2 : ℝ) • (k q + f q))) q := by
      refine ((h7.const_smul (2 : ℝ)).exp.contDiffAt.laplacian_sub contDiffAt_const).trans ?_
      rw [laplacian_const, Pi.zero_apply, sub_zero]
    have h9 := LaplacianDecay.exp_mul_laplacian_le (h7.const_smul (2 : ℝ)) q
    have h10 : Δ (fun q => (2 : ℝ) • (k q + f q)) q = 2 * Δ f q := by
      refine (laplacian_smul (2 : ℝ) h7.contDiffAt).trans (congrArg (2 * ·) ?_)
      refine (hk.contDiffAt.laplacian_add (contDiff_infty.1 hf 2).contDiffAt).trans ?_
      rw [hk0, zero_add]
    have h11 := h6.self_of_nhds
    beta_reduce at h11
    rw [(laplacian_congr_nhds h6).eq_of_nhds, h8, add_zero]
    refine le_trans ?_ h9
    rw [h10, h3, ← sub_add_cancel (Real.exp ((2 : ℝ) • (k q + f q))) 1, ← h11]
    linarith [mul_nonneg hκ.le (sq_nonneg (‖P (ofLp q)‖ ^ 2 * Real.exp (2 * f q) - 1))]

end SeibergWitten.VortexEnd

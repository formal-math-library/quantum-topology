import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Entire functions of polynomial growth

An entire function whose growth is at most that of a power is a polynomial.
-/

noncomputable section

open Polynomial Metric

namespace Canon

/-- An entire function of polynomial growth is a polynomial. -/
theorem exists_polynomial_eval_eq_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ}
    {N : ℕ} (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) : ∃ p : ℂ[X], ∀ z, f z = p.eval z := by
  induction N generalizing f C with
  | zero =>
    obtain ⟨c, hc⟩ := hf.exists_const_forall_eq_of_bounded
      ((isBounded_iff_forall_norm_le).2
        ⟨C, by rintro _ ⟨z, rfl⟩; simpa using hb z⟩)
    exact ⟨Polynomial.C c, fun z => by simp [hc z]⟩
  | succ N ih =>
    have hg : Differentiable ℂ (dslope f 0) := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hb 0)
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
    obtain ⟨p, hp⟩ := ih hg (C := B + 2 * C + ‖f 0‖) fun z => by
      have hpow : 1 ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · refine (hB z (by simpa using hz)).trans ?_
        nlinarith [norm_nonneg (f 0)]
      · have hmul : ‖z‖ * ‖dslope f 0 z‖ ≤ ‖f z‖ + ‖f 0‖ := by
          rw [← norm_mul]
          have h := sub_smul_dslope f 0 z
          rw [sub_zero, smul_eq_mul] at h
          rw [h]
          exact norm_sub_le _ _
        refine le_of_mul_le_mul_left ?_ (one_pos.trans hz)
        have h2 : (1 + ‖z‖) ^ (N + 1) ≤ 2 * ‖z‖ * (1 + ‖z‖) ^ N := by
          rw [pow_succ', mul_comm]; nlinarith
        have h3 : 1 ≤ ‖z‖ * (1 + ‖z‖) ^ N := by nlinarith
        nlinarith [hb z, mul_le_mul_of_nonneg_left h2 hC,
          mul_le_mul_of_nonneg_left h3 (norm_nonneg (f 0)),
          mul_nonneg hB₀ (mul_nonneg (norm_nonneg z) (zero_le_one.trans hpow))]
    refine ⟨Polynomial.C (f 0) + X * p, fun z => ?_⟩
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hp z] at h
    simp only [eval_add, eval_C, eval_mul, eval_X]
    rw [h]
    ring

end Canon

end

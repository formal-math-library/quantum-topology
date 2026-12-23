/-
Functions of the time that decay slowly.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weights that decay slowly

Bounded functions on a cylinder are square integrable after multiplication by a function that decays
at the ends. If this changes slowly, compared with its size, the products solve linear equations up
to small errors.

## Main results

* `SeibergWitten.MovingPath.exists_slowWeight`: such functions exist.
* `SeibergWitten.MovingPath.le_exp_mul_of_deriv`: their values at different times.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

/-- Functions that change slowly, compared with their size. -/
theorem le_exp_mul_of_deriv {β : ℝ → ℝ} {γ : ℝ} (hβ : Differentiable ℝ β)
    (hβγ : ∀ t, |deriv β t| ≤ γ * β t) (s t : ℝ) : β s ≤ Real.exp (γ * |s - t|) * β t := by
  have h1 (a t : ℝ) : HasDerivAt (fun t => Real.exp (a * t) * β t)
      (Real.exp (a * t) * (a * β t + deriv β t)) t :=
    ((((hasDerivAt_id t).const_mul a).exp).mul (hβ t).hasDerivAt).congr_deriv (by simp; ring)
  have h2 : Monotone fun t => Real.exp (γ * t) * β t :=
    monotone_of_hasDerivAt_nonneg (h1 γ) fun t =>
      mul_nonneg (Real.exp_pos _).le (by linarith [neg_le_of_abs_le (hβγ t)])
  have h3 : Antitone fun t => Real.exp (-γ * t) * β t :=
    antitone_of_hasDerivAt_nonpos (h1 (-γ)) fun t =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [le_of_abs_le (hβγ t)])
  rcases le_total s t with h | h
  · have h4 := mul_le_mul_of_nonneg_left (h2 h) (Real.exp_pos (-(γ * s))).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul] at h4
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), mul_sub, sub_eq_neg_add]
  · have h4 := mul_le_mul_of_nonneg_left (h3 h) (Real.exp_pos (γ * s)).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, one_mul] at h4
    rwa [abs_of_nonneg (sub_nonneg.2 h), mul_sub, sub_eq_add_neg, ← neg_mul]

/-- **Slow weights**: positive functions that are one for a long time and then decay slowly. -/
theorem exists_slowWeight {γ : ℝ} (hγ : 0 < γ) (R : ℝ) : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
    (∀ t, 0 < β t) ∧ (∀ t, |deriv β t| ≤ γ * β t) ∧ (Integrable fun t => β t ^ 2) ∧
      (∀ t, |t| ≤ R → β t = 1) ∧ ∃ C, ∀ t, β t ≤ C * (1 + t ^ 2)⁻¹ := by
  let f (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹
  let s (t : ℝ) : ℝ := Real.smoothTransition (t ^ 2 - 1)
  let b (t : ℝ) : ℝ := 1 - s t * (1 - f t)
  have hf0 (t : ℝ) : 0 < f t := by positivity
  have hf1 (t : ℝ) : f t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
  have hs0 (t : ℝ) : 0 ≤ s t := Real.smoothTransition.nonneg _
  have hs1 (t : ℝ) : s t ≤ 1 := Real.smoothTransition.le_one _
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_id.pow 2)).inv fun t => by positivity
  have hb : ContDiff ℝ ∞ b := contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.pow 2).sub contDiff_const)).mul (contDiff_const.sub hfs))
  have hbf (t : ℝ) (ht : 2 ≤ t ^ 2) : b t = f t := by
    simp [b, s, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t ^ 2 - 1)]
  have h1 (t : ℝ) : f t ≤ b t := by
    nlinarith [mul_nonneg (sub_nonneg.2 (hs1 t)) (sub_nonneg.2 (hf1 t))]
  have h2 (t : ℝ) : b t ≤ 1 := by
    linarith [mul_nonneg (hs0 t) (sub_nonneg.2 (hf1 t))]
  have h3 (t : ℝ) : b t ≤ 3 * f t := by
    rcases le_total 2 (t ^ 2) with ht | ht
    · linarith [hbf t ht, hf0 t]
    · refine (h2 t).trans ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |deriv b t| ≤ C * f t := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (f := fun t => deriv b t * (1 + t ^ 2)) ((hb.continuous_deriv (by simp)).mul
        (by fun_prop)).continuousOn
    refine ⟨max C 1, fun t => ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases ht : t ∈ Icc (-2) 2
    · have h4 := hC t ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
      exact h4.trans (le_max_left _ _)
    · have h4 : 2 < t ^ 2 := by
        by_contra! h4
        exact ht (abs_le.1 (abs_le_of_sq_le_sq (by linarith) (by norm_num)))
      have h5 : b =ᶠ[𝓝 t] f := ((continuous_pow 2).continuousAt.eventually_const_lt h4).mono
        fun x hx => hbf x hx.le
      have h6 : HasDerivAt f (-(2 * t) / (1 + t ^ 2) ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_add 1).fun_inv (by positivity)).congr_deriv (by simp)
      refine le_trans ?_ (le_max_right C 1)
      rw [h5.deriv_eq, h6.deriv, abs_div, abs_neg,
        abs_of_pos (show 0 < (1 + t ^ 2) ^ 2 by positivity),
        div_mul_eq_mul_div, div_le_one (by positivity), sq (1 + t ^ 2)]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;>
        nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  -- the weight at a large scale
  obtain ⟨c, hc1, hcR, hcC⟩ : ∃ c, 1 ≤ c ∧ R ≤ c ∧ C / γ ≤ c :=
    ⟨max 1 (max R (C / γ)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hc : 0 < c := one_pos.trans_le hc1
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [f] at this
    linarith [abs_nonneg (deriv b 0)]
  refine ⟨fun t => b (t / c), hb.comp (contDiff_id.div_const c), fun t => (hf0 _).trans_le (h1 _),
    fun t => ?_, ?_, fun t ht => ?_, 3 * c ^ 2, fun t => (h3 _).trans ?_⟩
  · have h4 := HasDerivAt.comp (h₂ := b) t ((hb.differentiable (by simp)) (t / c)).hasDerivAt
      ((hasDerivAt_id t).div_const c)
    change |deriv (b ∘ fun t => id t / c) t| ≤ _
    rw [h4.deriv, abs_mul, abs_of_pos (one_div_pos.2 hc), mul_one_div, div_le_iff₀ hc]
    refine (hC _).trans ((mul_le_mul_of_nonneg_left (h1 _) hC0).trans ?_)
    rw [div_le_iff₀' hγ] at hcC
    nlinarith [(hf0 (t / c)).trans_le (h1 _)]
  · have h4 : Integrable fun t : ℝ => 3 * (1 + (t / c) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_div hc.ne').const_mul 3
    refine h4.mono' (hb.continuous.comp (continuous_id.div_const c) |>.pow 2).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_of_le_one ((hf0 _).le.trans (h1 _)) (h2 _) two_ne_zero).trans (h3 _)
  · have h4 : (t / c) ^ 2 - 1 ≤ 0 := by
      rw [sub_nonpos, div_pow, div_le_one (by positivity)]
      exact sq_le_sq' (by linarith [abs_le.1 (ht.trans hcR)]) (abs_le.1 (ht.trans hcR)).2
    simp [b, s, Real.smoothTransition.zero_of_nonpos h4]
  · have h4 : (1 + (t / c) ^ 2)⁻¹ = c ^ 2 * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [div_pow]
      field_simp
    rw [mul_assoc, show f (t / c) = _ from h4]
    gcongr
    exact one_le_pow₀ hc1

end SeibergWitten.MovingPath

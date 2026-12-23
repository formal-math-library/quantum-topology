/-
Differences of the sheets of a curve near an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville

/-!
# Differences of sheets

The distance of two sheets of a holomorphic curve near an end decays exponentially, like the larger
one of them. So its derivatives are bounded by the distance itself.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_norm_iteratedDeriv_sub_le`: the derivatives.
-/

open Complex Filter Metric

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- Over bounded distances the sheets change by bounded factors. -/
theorem IsSheets.exists_norm_le_mul (ha : IsSheets τ φ S a) (hτ : 0 < τ) : ∃ C S' : ℝ, 0 < C ∧
    S ≤ S' ∧ ∀ i b c, S' < b.re → S' < c.re → ‖c - b‖ ≤ 1 → ‖a i c‖ ≤ C * ‖a i b‖ := by
  have h (i : Fin m) : ∀ᶠ C in atTop, ∀ᶠ S' in atTop, ∀ b c : ℂ, S' < b.re → S' < c.re →
      ‖c - b‖ ≤ 1 → ‖a i c‖ ≤ C * ‖a i b‖ := by
    obtain h | ⟨μ, K, S', -, -, hμ, -, -, -, h⟩ := ha.exists_exponent hτ i
    · refine Eventually.of_forall fun C => (eventually_ge_atTop S).mono fun S' hS b c hb hc _ => ?_
      rw [h b (hS.trans_lt hb), h c (hS.trans_lt hc), norm_zero, mul_zero]
    · filter_upwards [eventually_ge_atTop (K * Real.exp μ * K)] with C hC
      filter_upwards [eventually_ge_atTop S'] with S₁ hS b c hb hc hbc
      have h1 := (h b (hS.trans_lt hb)).1
      have h2 := (h c (hS.trans_lt hc)).2
      have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) (Real.exp_pos _)
      have h3 : Real.exp (-(μ * c.re)) ≤ Real.exp μ * Real.exp (-(μ * b.re)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h4 := (abs_le.1 ((abs_re_le_norm (c - b)).trans hbc)).1
        rw [sub_re] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hμ.le
        linarith
      calc ‖a i c‖ ≤ K * (Real.exp μ * (K * ‖a i b‖)) := h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)) hK)
        _ = K * Real.exp μ * K * ‖a i b‖ := by ring
        _ ≤ C * ‖a i b‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have h1 := eventually_all.2 h
  simp only [← eventually_all] at h1
  obtain ⟨C, h1, hC⟩ := (h1.and (eventually_gt_atTop 0)).exists
  obtain ⟨S', h1, hS⟩ := (h1.and (eventually_ge_atTop S)).exists
  exact ⟨C, S', hC, hS, h1⟩

/-- **The derivatives of the difference** of two sheets are bounded by the difference. -/
theorem IsSheets.exists_norm_iteratedDeriv_sub_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) (n : ℕ) :
    ∃ C S' : ℝ, S ≤ S' ∧ ∀ i j b, S' < b.re →
      ‖iteratedDeriv n (a i) b - iteratedDeriv n (a j) b‖ ≤ C * ‖a i b - a j b‖ := by
  obtain ⟨C, S', hC, hS, h⟩ := ha.exists_norm_le_mul hτ
  obtain ⟨c, hc, hle⟩ := ha.exists_le
  refine ⟨n.factorial * (2 * C / c), S' + 1, by linarith, fun i j b hb => ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · simp
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hbS : S < b.re := by linarith
  have h1 (i : Fin m) : ContDiffAt ℂ n (a i) b :=
    ((ha.differentiableOn i).contDiffOn hU).contDiffAt (hU.mem_nhds hbS)
  have h2 (z : ℂ) (hz : z ∈ closedBall b 1) : S' < z.re := by
    have h3 := (abs_le.1 ((abs_re_le_norm (z - b)).trans (mem_closedBall_iff_norm.1 hz))).1
    rw [sub_re] at h3
    linarith
  rw [← iteratedDeriv_sub (h1 i) (h1 j)]
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := 2 * C / c * ‖a i b - a j b‖) n
    one_pos (((ha.differentiableOn i).sub (ha.differentiableOn j)).diffContOnCl_ball
      fun z hz => hS.trans_lt (h2 z hz)) fun z hz => ?_).trans_eq
        (by rw [one_pow, div_one, mul_assoc])
  have h3 := h2 z (sphere_subset_closedBall hz)
  have h4 (i : Fin m) : ‖a i z‖ ≤ C * ‖a i b‖ :=
    h i b z (by linarith) h3 (mem_closedBall_iff_norm.1 (sphere_subset_closedBall hz))
  have h5 := hle i j hij b hbS
  have h6 := hle j i hij.symm b hbS
  rw [norm_sub_rev (a j b)] at h6
  refine (norm_sub_le _ _).trans ((add_le_add (h4 i) (h4 j)).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h5 h6) hC.le]

end SeibergWitten.VortexEnd

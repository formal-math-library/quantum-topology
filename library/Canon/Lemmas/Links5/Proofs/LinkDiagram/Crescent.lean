/-
The crescents between two circles of the plane are connected.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Crescents

The part of the disc of radius one about `-1 / 2` outside the closed disc of radius one about
`1 / 2` is connected: in polar coordinates about `1 / 2` it is convex.  So is its mirror image.

## Main results

* `Links5.isPreconnected_crescent`, `Links5.isPreconnected_crescent'`: the two crescents.
-/

open Set Metric Complex

noncomputable section

namespace Links5

/-- The crescent on the left is connected. -/
theorem isPreconnected_crescent :
    IsPreconnected (ball (-(1 / 2) : ℂ) 1 \ closedBall (1 / 2 : ℂ) 1) := by
  set A : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ p.2 < 2 * Real.cos p.1} ∩
    {p | 1 < p.2} with hA
  have hc : Convex ℝ A :=
    ((strictConcaveOn_cos_Icc.concaveOn.smul zero_le_two).convex_strict_hypograph).inter
      ((convex_Ioi (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  set F : ℝ × ℝ → ℂ := fun p => 1 / 2 - p.2 * exp (p.1 * I) with hF
  have hFc : Continuous F := by fun_prop
  have hn : ∀ t ρ : ℝ, ‖(1 : ℂ) - ρ * exp (t * I)‖ ^ 2 = 1 - 2 * ρ * Real.cos t + ρ ^ 2 := by
    intro t ρ
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have himage : F '' A = ball (-(1 / 2) : ℂ) 1 \ closedBall (1 / 2 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, ρ⟩, ⟨⟨ht, h1⟩, h2⟩, rfl⟩
      simp only [Set.mem_ofPred_eq] at h1 h2
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, show F (t, ρ) - -(1 / 2) = 1 - ρ * exp (t * I) by
          simp only [hF]; ring]
        have := hn t ρ
        nlinarith [norm_nonneg ((1 : ℂ) - ρ * exp (t * I))]
      · rw [mem_closedBall, dist_eq_norm, show F (t, ρ) - 1 / 2 = -(ρ * exp (t * I)) by
          simp only [hF]; ring, norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
          Real.norm_of_nonneg (by linarith), not_le]
        exact h2
    · rintro ⟨h1, h2⟩
      rw [mem_ball, dist_eq_norm] at h1
      rw [mem_closedBall, dist_eq_norm, not_le] at h2
      have hw : F (arg (1 / 2 - z), ‖1 / 2 - z‖) = z := by
        simp only [hF, norm_mul_exp_arg_mul_I]
        ring
      have h3 : 1 < ‖1 / 2 - z‖ := by rwa [norm_sub_rev]
      have h4 := hn (arg (1 / 2 - z)) ‖1 / 2 - z‖
      rw [norm_mul_exp_arg_mul_I, show (1 : ℂ) - (1 / 2 - z) = z - -(1 / 2) by ring] at h4
      have h5 : ‖1 / 2 - z‖ < 2 * Real.cos (arg (1 / 2 - z)) := by
        have : ‖z - -(1 / 2)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - -(1 / 2))]
        nlinarith
      refine ⟨_, ⟨⟨?_, h5⟩, h3⟩, hw⟩
      refine abs_le.1 (abs_arg_le_pi_div_two_iff.2 ?_)
      have h6 : 0 < Real.cos (arg (1 / 2 - z)) := by linarith
      rw [cos_arg (norm_pos_iff.1 (by linarith)), div_pos_iff_of_pos_right (by linarith)] at h6
      exact h6.le
  rw [← himage]
  exact hc.isPreconnected.image F hFc.continuousOn

/-- The crescent on the right is connected. -/
theorem isPreconnected_crescent' :
    IsPreconnected (ball (1 / 2 : ℂ) 1 \ closedBall (-(1 / 2) : ℂ) 1) := by
  have h := isPreconnected_crescent.image (fun z : ℂ => -z) continuous_neg.continuousOn
  have e : (fun z : ℂ => -z) '' (ball (-(1 / 2) : ℂ) 1 \ closedBall (1 / 2 : ℂ) 1) =
      ball (1 / 2 : ℂ) 1 \ closedBall (-(1 / 2) : ℂ) 1 := by
    rw [image_neg_eq_neg]
    ext z
    simp only [Set.mem_neg, mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm]
    rw [← norm_neg (-z - -(1 / 2)), ← norm_neg (-z - 1 / 2)]
    ring_nf
  rwa [e] at h

end Links5

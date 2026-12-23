/-
Holomorphic discs whose boundary does not wind around the unit circle.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Discs between the axes and the circle

Let a holomorphic disc map the right half of its boundary to the coordinate axes and the left half
to the unit circle, with an argument that ends where it starts.  At a point `p` off the axes and the
circle the function `1 - f / p` has a continuous argument along both halves that returns to its
value, so the disc omits `p`.  As an open set omits no such point, the disc is constant.

## Main results

* `Supplements.StripCount.eq_of_lift`: the disc is constant.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real

namespace Supplements.StripCount

/-- An open set that is not empty has a point off the two axes and the unit circle. -/
theorem exists_off {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, p.re ≠ 0 ∧ p.im ≠ 0 ∧ ‖p‖ ≠ 1 := by
  by_contra! h
  have hre : interior {z : ℂ | z.re = 0} = ∅ := by
    rw [← frontier_setOfPred_re_le]
    exact interior_frontier (isClosed_le continuous_re continuous_const)
  have him : interior {z : ℂ | z.im = 0} = ∅ := by
    rw [← frontier_setOfPred_im_le]
    exact interior_frontier (isClosed_le continuous_im continuous_const)
  have hsub : U ⊆ {z : ℂ | z.re = 0} ∪ ({z | z.im = 0} ∪ sphere 0 1) := fun p hp => by
    by_cases h1 : p.re = 0
    · exact Or.inl h1
    by_cases h2 : p.im = 0
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 (h p hp h1 h2)))
  refine hne.ne_empty (subset_empty_iff.1 ((hU.subset_interior_iff.2 hsub).trans_eq ?_))
  rw [interior_union_isClosed_of_interior_empty (isClosed_eq continuous_re continuous_const)
      (by rw [interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_im continuous_const) (interior_sphere _ one_ne_zero), him]), hre]

variable {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
  (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0 ∨ (f z).re = 0)
  {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (π / 2) (3 * π / 2)))
  (hβ : ∀ t ∈ Icc (π / 2) (3 * π / 2), f (exp (t * I)) = exp (a t * I))
  (hend : a (π / 2) = a (3 * π / 2))

include hc hd hα ha hβ hend in
/-- A disc whose boundary does not wind around the circle omits every point off the two axes and the
circle. -/
theorem ne_of_off {p : ℂ} (hre : p.re ≠ 0) (him : p.im ≠ 0) (hn : ‖p‖ ≠ 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ p := by
  have hp : p ≠ 0 := fun h => hre (by simp [h])
  have hfc : Continuous fun t : ℝ => f (exp (t * I)) :=
    (hc.mono sphere_subset_closedBall).comp_continuous (by fun_prop)
      fun t => by simp [norm_exp_ofReal_mul_I]
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (continuousAt_arg hz).continuousWithinAt
  have hI : f I = f (-I) := by
    have h := hβ _ (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
    have h' := hβ _ (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
    rw [exp_pi_div_two_mul_I'] at h
    rw [exp_three_pi_div_two_mul_I] at h'
    rw [h, h', hend]
  have hαt : ∀ t ∈ Icc (-(π / 2)) (π / 2), 1 - f (exp (t * I)) / p ∈ slitPlane := by
    intro t ht
    have h := hα _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    set w := f (exp (t * I))
    rw [mem_slitPlane_iff]
    by_cases him' : (1 - w / p).im = 0
    · left
      simp only [sub_im, one_im, zero_sub, neg_eq_zero] at him'
      have hw : w = ((w / p).re : ℂ) * p := by
        rw [show ((w / p).re : ℂ) = w / p from Complex.ext rfl (by simp [him']),
          div_mul_cancel₀ _ hp]
      have hw0 : (w / p).re = 0 := by
        rcases h with h | h <;> rw [hw] at h <;> simp at h <;>
          exact h.resolve_right (by assumption)
      simp [hw0]
    · exact Or.inr him'
  have hsmall : ∀ q : ℂ, ‖q‖ < 1 → 1 - q ∈ slitPlane := fun q hq =>
    mem_slitPlane_iff.2 (Or.inl (by
      simp only [sub_re, one_re]; linarith [Complex.re_le_norm q]))
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2), ‖f (exp (t * I))‖ = 1 := fun t ht => by
    rw [hβ t ht, norm_exp_ofReal_mul_I]
  have c₁ : ContinuousOn (fun t : ℝ => arg (1 - f (exp (t * I)) / p)) (Icc (-(π / 2)) (π / 2)) :=
    hargc.comp (continuous_const.sub (hfc.div_const p)).continuousOn hαt
  have e₁ : ∀ t ∈ Icc (-(π / 2)) (π / 2), exp ((arg (1 - f (exp (t * I)) / p) : ℝ) * I) =
      (1 - f (exp (t * I)) / p) / ‖1 - f (exp (t * I)) / p‖ := fun t ht =>
    exp_arg_mul_I (slitPlane_ne_zero (hαt t ht))
  have hwind : HasWinding (fun z => 1 - f z / p) 0 := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hne : ∀ t ∈ Icc (π / 2) (3 * π / 2), f (exp (t * I)) ≠ 0 := fun t ht h => by
        simpa [h] using hβt t ht
      have hs : ∀ t ∈ Icc (π / 2) (3 * π / 2), 1 - p / f (exp (t * I)) ∈ slitPlane :=
        fun t ht => hsmall _ (by rw [norm_div, hβt t ht, div_one]; exact hlt)
      refine ⟨_, fun t => a t + arg (-p⁻¹) + arg (1 - p / f (exp (t * I))), c₁,
        (ha.add continuousOn_const).add (hargc.comp (continuousOn_const.sub
          (continuousOn_const.div hfc.continuousOn hne)) hs), e₁, fun t ht => ?_, ?_⟩
      · have h2 : -p⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hp)
        have hprod : 1 - f (exp (t * I)) / p =
            f (exp (t * I)) * -p⁻¹ * (1 - p / f (exp (t * I))) := by
          have := hne t ht
          field_simp
          ring
        push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, ← hβ t ht, exp_arg_mul_I h2,
          exp_arg_mul_I (slitPlane_ne_zero (hs t ht)), hprod]
        simp only [norm_mul, Complex.ofReal_mul, hβt t ht, one_mul]
        ring
      · simp only [exp_pi_div_two_mul_I', ModelDisk.exp_neg_pi_div_two_mul_I,
          exp_three_pi_div_two_mul_I, hI, hend]
        simp
    · have hs : ∀ t ∈ Icc (π / 2) (3 * π / 2), 1 - f (exp (t * I)) / p ∈ slitPlane :=
        fun t ht => hsmall _ (by
          rw [norm_div, hβt t ht, div_lt_one (norm_pos_iff.2 hp)]; exact hgt)
      refine ⟨_, fun t => arg (1 - f (exp (t * I)) / p), c₁,
        hargc.comp (continuous_const.sub (hfc.div_const p)).continuousOn hs, e₁,
        fun t ht => exp_arg_mul_I (slitPlane_ne_zero (hs t ht)), ?_⟩
      simp only [exp_pi_div_two_mul_I', ModelDisk.exp_neg_pi_div_two_mul_I,
        exp_three_pi_div_two_mul_I, hI]
      simp
  intro z hz hzp
  exact hwind.forall_ne_zero_of_zero (continuousOn_const.sub (hc.div_const p))
    ((differentiableOn_const _).sub (hd.div_const p)) z hz (by simp [hzp, hp])

include hc hd hα ha hβ hend in
/-- **A holomorphic disc whose boundary does not wind around the circle is constant**, if it maps
the right half of its boundary to the axes and the left half to the circle. -/
theorem eq_of_lift : ∀ z ∈ closedBall (0 : ℂ) 1, f z = f (-I) := by
  obtain ⟨c, hc'⟩ : ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with h | h
    · exact h
    · exfalso
      obtain ⟨p, ⟨z, hz, rfl⟩, h1, h2, h3⟩ := exists_off (h _ subset_rfl isOpen_ball)
        ((nonempty_ball.2 one_pos).image f)
      exact ne_of_off hc hd hα ha hβ hend h1 h2 h3 z (ball_subset_closedBall hz) rfl
  have he : EqOn f (fun _ => c) (closedBall 0 1) :=
    (show EqOn f (fun _ => c) (ball 0 1) from hc').of_subset_closure hc continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  intro z hz
  rw [he hz, he (show -I ∈ closedBall (0 : ℂ) 1 by simp)]

end Supplements.StripCount

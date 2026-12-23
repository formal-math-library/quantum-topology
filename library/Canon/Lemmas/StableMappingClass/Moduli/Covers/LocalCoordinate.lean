/-
Injectivity of a perturbed translation on a disc.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Local coordinates for a perturbed cover

A function uniformly close to `a + z` on a disc is injective on a smaller disc and covers a disc
around `a`.  These are the simple points in the recognition of a curve by its branch values.

## Main results

* `StableMappingClass.Moduli.norm_deriv_le_div_sub`
* `StableMappingClass.Moduli.injOn_of_norm_sub_id_le`
-/

open Set Metric Complex

noncomputable section

namespace StableMappingClass.Moduli

/-- Cauchy's estimate on a smaller concentric disc. -/
lemma norm_deriv_le_div_sub {g : ℂ → ℂ} {c z : ℂ} {ρ σ η : ℝ} (hσ : σ < ρ)
    (hg : DifferentiableOn ℂ g (ball c ρ)) (hη : ∀ x ∈ ball c ρ, ‖g x‖ ≤ η)
    (hz : z ∈ closedBall c σ) : ‖deriv g z‖ ≤ η / (ρ - σ) := by
  have hd : dist z c ≤ σ := hz
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη z (mem_ball.2 (hd.trans_lt hσ)))
  suffices ∀ R : ℝ, 0 < R → R < ρ - σ → ‖deriv g z‖ * R ≤ η by
    rw [le_div_iff₀ (sub_pos.2 hσ)]
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    rcases eq_or_lt_of_le (norm_nonneg (deriv g z)) with h0 | h0
    · rw [← h0, zero_mul] at hb
      linarith
    · rcases le_or_gt b 0 with hb0 | hb0
      · linarith
      · have hR := this (b / ‖deriv g z‖) (div_pos hb0 h0)
          ((div_lt_iff₀ h0).2 (by linarith [hb]))
        rwa [mul_div_cancel₀ _ h0.ne'] at hR
  intro R hR hRlt
  have hsub : closedBall z R ⊆ ball c ρ := closedBall_subset_ball' (by linarith)
  rw [← le_div_iff₀ hR]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    ((hg.mono hsub).diffContOnCl_ball subset_rfl)
    fun x hx => hη x (hsub (sphere_subset_closedBall hx))

/-- A function uniformly close to a translation on a disc is injective with non-zero derivative
on the disc of half the radius, whose image contains a disc around the translated centre. -/
theorem injOn_of_norm_sub_id_le {f : ℂ → ℂ} {a : ℂ} {ρ η : ℝ} (hρ : 0 < ρ)
    (hη : η ≤ ρ / 16) (hf : DifferentiableOn ℂ f (ball 0 ρ))
    (hb : ∀ z ∈ ball (0 : ℂ) ρ, ‖f z - (a + z)‖ ≤ η) :
    InjOn f (closedBall 0 (ρ / 2)) ∧ (∀ z ∈ closedBall (0 : ℂ) (ρ / 2), deriv f z ≠ 0) ∧
      ball a (ρ / 8) ⊆ f '' closedBall 0 (ρ / 2) := by
  set g : ℂ → ℂ := fun z => f z - (a + z) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 ρ) := hf.sub ((differentiableOn_id).const_add a)
  have hsub : closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
  have hder : ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), ‖deriv g z‖ ≤ 1 / 4 := fun z hz =>
    (norm_deriv_le_div_sub (by linarith) hgd hb hz).trans (by
      rw [div_le_iff₀ (by linarith)]; linarith)
  have hfd : ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz))
  have hlip : ∀ x ∈ closedBall (0 : ℂ) (ρ / 2), ∀ y ∈ closedBall (0 : ℂ) (ρ / 2),
      3 / 4 * ‖x - y‖ ≤ ‖f x - f y‖ := by
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hgd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hder
      (convex_closedBall _ _) hy hx
    have he : f x - f y = (x - y) + (g x - g y) := by simp only [hg]; ring
    have := norm_sub_norm_le (x - y) (-(g x - g y))
    rw [norm_neg, sub_neg_eq_add, ← he] at this
    linarith
  refine ⟨fun x hx y hy e => ?_, fun z hz e => ?_, fun T hT => ?_⟩
  · have := hlip x hx y hy
    rw [e, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))
  · have h := hder z hz
    rw [hg, deriv_fun_sub (hfd z hz) (differentiableAt_fun_id.const_add a), deriv_const_add, e,
      show deriv (fun y : ℂ => y) z = 1 from deriv_id z] at h
    norm_num at h
  · have hd : DiffContOnCl ℂ f (ball 0 (ρ / 2)) := hf.diffContOnCl_ball hsub
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (ρ / 2) := mem_closedBall_self (by linarith)
    refine hd.ball_subset_image_closedBall (ε := 3 / 4 * (ρ / 2)) (by linarith) (fun z hz => ?_)
      ?_ ?_
    · have h := hlip z (sphere_subset_closedBall hz) 0 h0
      rw [sub_zero, mem_sphere_zero_iff_norm.1 hz] at h
      exact h
    · by_contra hcon
      rw [Filter.not_frequently] at hcon
      have hev : f =ᶠ[nhds 0] fun _ => f 0 := hcon.mono fun z hz => not_not.1 hz
      have h := hder 0 h0
      rw [hg, deriv_fun_sub (hfd 0 h0) (differentiableAt_fun_id.const_add a), deriv_const_add,
        hev.deriv_eq, deriv_const, show deriv (fun y : ℂ => y) 0 = 1 from deriv_id 0] at h
      norm_num at h
    · have h := hb 0 (mem_ball_self hρ)
      rw [add_zero] at h
      rw [mem_ball, dist_eq_norm] at hT ⊢
      have := norm_sub_le_norm_sub_add_norm_sub T a (f 0)
      rw [norm_sub_rev a] at this
      linarith

end StableMappingClass.Moduli

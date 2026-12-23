import Canon.Other.Proofs.Lemmas.Braid.Braiding.Push
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Difference quotients

The difference quotient `dslope f a b`, extended to `a = b` by the derivative, lets one argument
show that a curve is immersed and that nearby parameters have distinct images.
-/

open Set

namespace Canon.Braiding

open Link (planeCross)

variable {f : ℝ → ℝ} {g : ℝ → ℝ × ℝ} {u : ℝ × ℝ} {a b : ℝ}

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dslope_fun_add {f g : ℝ → E} (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (b : ℝ) : dslope (fun x => f x + g x) a b = dslope f a b + dslope g a b := by
  rcases eq_or_ne b a with rfl | h
  · simp only [dslope_same]
    exact (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · simp only [dslope_of_ne _ h, slope_def_module, ← smul_add]
    congr 1
    abel

theorem dslope_fun_const_smul {f : ℝ → E} (hf : DifferentiableAt ℝ f a) (c b : ℝ) :
    dslope (fun x => c • f x) a b = c • dslope f a b := by
  rcases eq_or_ne b a with rfl | h
  · simp only [dslope_same]
    exact (hf.hasDerivAt.const_smul c).deriv
  · simp only [dslope_of_ne _ h, slope_def_module, smul_sub, smul_comm c]

theorem dslope_fun_sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) a) (b : ℝ) :
    dslope (fun x => ∑ k ∈ s, f k x) a b = ∑ k ∈ s, dslope (f k) a b := by
  rcases eq_or_ne b a with rfl | h
  · simpa [dslope_same] using (HasDerivAt.fun_sum fun k hk => (hf k hk).hasDerivAt).deriv
  · simp only [dslope_of_ne _ h, slope_def_module, ← Finset.sum_sub_distrib, Finset.smul_sum]

theorem norm_dslope_le {f : ℝ → E} {C : ℝ} (hf : Differentiable ℝ f)
    (hC : ∀ x, ‖deriv f x‖ ≤ C) (a b : ℝ) : ‖dslope f a b‖ ≤ C := by
  rcases eq_or_ne b a with rfl | h
  · simpa [dslope_same] using hC b
  · have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hC x)
      (mem_univ a) (mem_univ b)
    rw [dslope_of_ne _ h, slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.2 (sub_ne_zero.2 h))]
    rwa [mul_comm] at this

end Rules

theorem exists_dslope_eq_deriv (hf : Differentiable ℝ f) (a b : ℝ) :
    ∃ x ∈ uIcc a b, dslope f a b = deriv f x := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    exact ⟨x, Icc_subset_uIcc (Ioo_subset_Icc_self hx),
      by rw [dslope_of_ne _ h.ne', slope_def_field, e]⟩
  · exact ⟨a, left_mem_uIcc, dslope_same _ _⟩
  · obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    exact ⟨x, Icc_subset_uIcc' (Ioo_subset_Icc_self hx),
      by rw [dslope_of_ne _ h.ne, slope_comm, slope_def_field, e]⟩

theorem hasDerivAt_planeCross {g' : ℝ × ℝ} {t : ℝ} (hg : HasDerivAt g g' t) (u : ℝ × ℝ) :
    HasDerivAt (fun x => planeCross u (g x)) (planeCross u g') t :=
  ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg).const_mul u.1).sub
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg).const_mul u.2))

/-- The mean value theorem for the component at right angles to `u`. -/
theorem exists_planeCross_dslope (hg : Differentiable ℝ g) (u : ℝ × ℝ) (a b : ℝ) :
    ∃ x ∈ uIcc a b, planeCross u (dslope g a b) = planeCross u (deriv g x) := by
  have hd : Differentiable ℝ fun x => planeCross u (g x) := fun x =>
    (hasDerivAt_planeCross (hg x).hasDerivAt u).differentiableAt
  obtain ⟨x, hx, e⟩ := exists_dslope_eq_deriv hd a b
  refine ⟨x, hx, ?_⟩
  rw [← (hasDerivAt_planeCross (hg x).hasDerivAt u).deriv, ← e]
  rcases eq_or_ne b a with rfl | h
  · rw [dslope_same, dslope_same, (hasDerivAt_planeCross (hg b).hasDerivAt u).deriv]
  · rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_module, slope_def_field,
      planeCross_smul_right, div_eq_inv_mul]
    simp only [planeCross, Prod.fst_sub, Prod.snd_sub]
    ring

/-- The product rule for a pushed curve, with the factors split either way. -/
theorem dslope_smul_push (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (u : ℝ × ℝ) (b : ℝ) :
    dslope (fun x => f x • push u (g x)) a b =
      dslope f a b • push u (g a) + f b • push u (dslope g a b) ∧
    dslope (fun x => f x • push u (g x)) a b =
      dslope f a b • push u (g b) + f a • push u (dslope g a b) := by
  rcases eq_or_ne b a with rfl | h
  · have := (hf.hasDerivAt.smul (HasDerivAt.push hg.hasDerivAt u)).deriv
    simp only [dslope_same]
    refine ⟨?_, ?_⟩ <;> rw [add_comm] <;> exact this
  · simp only [dslope_of_ne _ h, slope_def_module, smul_eq_mul]
    have hs : push u ((b - a)⁻¹ • (g b - g a)) = (b - a)⁻¹ • (push u (g b) - push u (g a)) := by
      rw [← push_sub]
      simp only [push, planeDot_smul_left, smul_smul]
      congr 1
      ring
    rw [hs]
    constructor <;> module

end Canon.Braiding

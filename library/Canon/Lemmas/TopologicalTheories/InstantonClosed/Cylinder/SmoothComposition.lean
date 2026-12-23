/-
Smooth maps applied to bounded smooth paths, with an exponential weight.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth maps of bounded smooth paths

A smooth map whose derivatives are bounded on bounded sets takes bounded smooth paths to bounded
smooth paths.  A weight which keeps the distance of the path from a point bounded smooth keeps the
distance of the values from the value at that point bounded smooth.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBddSmooth.comp_contDiff`: composition.
* `FarTopology.InstantonClosed.Cylinder.isBddSmooth_weight_comp_sub`: composition with a weight.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Type u} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {p : ℝ → X} {Φ : X → Y}

/-- The derivative of a map with bounded derivatives has bounded derivatives. -/
theorem exists_bound_iteratedFDeriv_fderiv
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (fderiv ℝ Φ) x‖ ≤ C :=
  (hb (k + 1) R).imp fun _ hC x hx => norm_iteratedFDeriv_fderiv.trans_le (hC x hx)

/-- **Composition**: a smooth map with derivatives bounded on bounded sets takes bounded smooth
paths to bounded smooth paths. -/
theorem IsBddSmooth.comp_contDiff {j : ℕ} (hp : IsBddSmooth j p) (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) :
    IsBddSmooth j fun t => Φ (p t) := by
  have hbd : ∃ C, ∀ t, ‖Φ (p t)‖ ≤ C := by
    obtain ⟨R, hR⟩ := hp.exists_bound
    obtain ⟨C, hC⟩ := hb 0 R
    exact ⟨C, fun t => norm_iteratedFDeriv_zero.symm.trans_le (hC _ (hR t))⟩
  induction j generalizing Y with
  | zero => exact ⟨hΦ.continuous.comp hp.continuous, hbd⟩
  | succ j ih =>
    obtain ⟨hpb, p', hd, hp'⟩ := id hp
    have hΦ' : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    obtain ⟨R, hR⟩ := hpb
    obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hb 0 R
    exact ⟨hbd, _, fun t =>
      ((hΦ.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t),
      (ih hp.of_succ hΦ' (exists_bound_iteratedFDeriv_fderiv hb)
        ⟨C, fun t => norm_iteratedFDeriv_zero.symm.trans_le (hC _ (hR t))⟩).clmApply hp'⟩

/-- **Composition with a weight**: if the weighted distance of a path from a point is bounded
smooth, so is the weighted distance of the values from the value at the point. -/
theorem isBddSmooth_weight_comp_sub (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d) {q : X}
    (hp : ∀ j, IsBddSmooth j p) (hw : ∀ j, IsBddSmooth j fun t => exp (φ t) • (p t - q)) :
    ∀ j, IsBddSmooth j fun t => exp (φ t) • (Φ (p t) - Φ q) := by
  obtain ⟨Rp, hRp⟩ := (hp 0).exists_bound
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hb 0 (max Rp ‖q‖)
  have hlip : ∀ t, ‖Φ (p t) - Φ q‖ ≤ C * ‖p t - q‖ := fun t =>
    (convex_closedBall (0 : X) (max Rp ‖q‖)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hΦ.differentiable (by simp)) x)
      (fun x hx => norm_iteratedFDeriv_zero.symm.trans_le (hC x (mem_closedBall_zero_iff.1 hx)))
      (mem_closedBall_zero_iff.2 (le_max_right _ _))
      (mem_closedBall_zero_iff.2 ((hRp t).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q (le_max_right _ _))
  obtain ⟨D, hD⟩ := (hw 0).exists_bound
  have hbd : ∀ t, ‖exp (φ t) • (Φ (p t) - Φ q)‖ ≤ C * D := fun t => by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hlip t) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, ← norm_smul]
    exact mul_le_mul_of_nonneg_left (hD t) hC0
  -- the weighted velocity of the path
  have hp' : ∀ j, IsBddSmooth j fun t => exp (φ t) • deriv p t := fun j => by
    obtain ⟨-, p', hpd, -⟩ := hp 1
    have hs : ∀ t, HasDerivAt (fun s => exp (φ s) • (p s - q))
        (exp (φ t) • p' t + (exp (φ t) * d t) • (p t - q)) t := fun t =>
      (hφ t).exp.fun_smul ((hpd t).sub_const q)
    have heq : (fun t => exp (φ t) • deriv p t) = fun t =>
        deriv (fun s => exp (φ s) • (p s - q)) t - d t • exp (φ t) • (p t - q) := funext fun t => by
      rw [(hs t).deriv, (hpd t).deriv, smul_smul, mul_comm (d t), add_sub_cancel_right]
    rw [heq]
    exact (forall_isBddSmooth_deriv hw j).sub
      ((hd j).bilinear (hw j) (ContinuousLinearMap.lsmul ℝ ℝ))
  have hΦ' : ∀ j, IsBddSmooth j fun t => fderiv ℝ Φ (p t) (exp (φ t) • deriv p t) := fun j =>
    ((hp j).comp_contDiff (hΦ.fderiv_right (by simp))
      (exists_bound_iteratedFDeriv_fderiv hb)).clmApply (hp' j)
  have hder : ∀ t, HasDerivAt (fun s => exp (φ s) • (Φ (p s) - Φ q))
      (fderiv ℝ Φ (p t) (exp (φ t) • deriv p t) + d t • exp (φ t) • (Φ (p t) - Φ q)) t :=
      fun t => by
    obtain ⟨-, p', hpd, -⟩ := hp 1
    refine ((hφ t).exp.fun_smul
      ((((hΦ.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t (hpd t)).sub_const
        (Φ q))).congr_deriv ?_
    rw [map_smul, (hpd t).deriv, smul_smul, mul_comm (d t)]
    rfl
  intro j
  induction j with
  | zero =>
    exact ⟨continuous_iff_continuousAt.2 fun t => (hder t).continuousAt, C * D, hbd⟩
  | succ j ih =>
    exact ⟨⟨C * D, hbd⟩, _, hder,
      (hΦ' j).add ((hd j).bilinear ih (ContinuousLinearMap.lsmul ℝ ℝ))⟩

end FarTopology.InstantonClosed.Cylinder

end

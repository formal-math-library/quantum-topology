/-
Operators depending smoothly on a point, applied to vectors depending smoothly on it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Application of operators with bounded derivatives

If a family of operators and a family of vectors are smooth with derivatives bounded on bounded
sets, so is the family of values.

## Main results

* `FarTopology.InstantonClosed.contDiff_clmApply_bound`: the statement.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded linear map has derivatives bounded on bounded sets. -/
theorem exists_bound_iteratedFDeriv_clm (L : X →L[ℝ] Y) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k L x‖ ≤ C := by
  refine ⟨‖L‖ * (|R| + 1), fun x hx => ?_⟩
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) (norm_nonneg L))
  · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg L) (le_add_of_nonneg_left (abs_nonneg R))
  · rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    positivity

/-- **Values of operators.** -/
theorem contDiff_clmApply_bound {f : X → Z →L[ℝ] Y} {g : X → Z} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (hgb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k g x‖ ≤ C) :
    ContDiff ℝ ∞ (fun x => f x (g x)) ∧
      (∀ x v, fderiv ℝ (fun x => f x (g x)) x v = fderiv ℝ f x v (g x) + f x (fderiv ℝ g x v)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (fun x => f x (g x)) x‖ ≤ C := by
  refine ⟨hf.clm_apply hg, fun x v => ?_, fun k R => ?_⟩
  · rw [((hf.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [add_comm]
  · choose A hA using fun l => hfb l R
    choose B hB using fun l => hgb l R
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |A i| * |B (k - i)|, fun x hx => ?_⟩
    refine (norm_iteratedFDeriv_clm_apply hf hg x (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hA i x hx).trans (le_abs_self _))
      (Nat.cast_nonneg _)) ((hB _ x hx).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

end FarTopology.InstantonClosed

end

/-
The evolution inequality of the derivatives of the curvature, with the top order separated.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompDerivative
import Canon.Lemmas.Riemannian.Tensor.FlowBridge

/-!
# Derivatives of the curvature along a Ricci flow

* `Riemannian.Coord.gradInner_derivSq_le`: `|d fₖ|² ≤ 4 fₖ fₖ₊₁` for `fₖ = |∇ᵏRm|²`.
* `Riemannian.Coord.exists_heat_derivSq_split`: for `k ≥ 1`,
  `(∂ₜ - Δ) fₖ ≤ -2 fₖ₊₁ + c |Rm| fₖ + c √fₖ ∑_{0<i<k} √fᵢ √fₖ₋ᵢ`.
-/

open scoped ContDiff
open Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The differential of `|∇ᵏRm|²` is controlled by it and the next order. -/
theorem gradInner_derivSq_le (hg : IsMetricOn g U) (hy : y ∈ U) (k : ℕ) :
    gradInner g (derivSq g k) (derivSq g k) y ≤ 4 * derivSq g k y * derivSq g (k + 1) y :=
  gradInner_compSq_le hg hy (contDiffOn_covIter hg (contDiffOn_rmComp hg) k)

/-- The inequality of Bernstein with the two terms of top order separated from the others. -/
theorem exists_heat_derivSq_split (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c, 0 ≤ c ∧ ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
      (U : Set (Space n)), IsFlowOn G I U → I.OrdConnected → I.Nontrivial →
      ∀ t ∈ I, ∀ y ∈ U, ∃ f', HasDerivWithinAt (fun s => derivSq (G s) k y) f' I t ∧
        f' - lap (G t) (derivSq (G t) k) y ≤ -2 * derivSq (G t) (k + 1) y +
          c * √(derivSq (G t) 0 y) * derivSq (G t) k y +
          c * √(derivSq (G t) k y) *
            ∑ i ∈ Ico 1 k, √(derivSq (G t) i y) * √(derivSq (G t) (k - i) y) := by
  obtain ⟨c, hc, h⟩ := exists_heat_derivSq_le n k
  refine ⟨2 * c, by positivity, fun G I U hG hI hI' t ht y hy => ?_⟩
  obtain ⟨f', hf', hle⟩ := h G I U hG hI hI' t ht y hy
  refine ⟨f', hf', hle.trans ?_⟩
  have hk0 : 0 ≤ derivSq (G t) k y := compSq_nonneg (hG.isMetricOn t) hy _
  rw [range_eq_Ico, sum_Ico_succ_top (Nat.zero_le k), sum_eq_sum_Ico_succ_bot hk,
    Nat.sub_self, Nat.sub_zero, zero_add]
  have hS : 0 ≤ c * (√(derivSq (G t) k y) *
      ∑ i ∈ Ico 1 k, √(derivSq (G t) i y) * √(derivSq (G t) (k - i) y)) :=
    mul_nonneg hc (mul_nonneg (Real.sqrt_nonneg _)
      (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  linear_combination hS + 2 * c * √(derivSq (G t) 0 y) * (Real.mul_self_sqrt hk0).le

end Coord

end Riemannian

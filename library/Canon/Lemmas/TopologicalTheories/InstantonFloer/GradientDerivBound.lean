/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz

/-!
# The derivative of the gradient is linear in the norm of the perturbation

At every connection the derivative of the gradient is bounded in the supremum and, being
symmetric, in square mean, by the norm of the perturbation with constants of the family alone.

## Main results

* `FarTopology.InstantonClosed.exists_norm_gradientDeriv_le`: the supremum.
* `FarTopology.InstantonClosed.exists_sqMean_gradientDeriv_le`: the square mean.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **The derivative of the gradient in the supremum**, uniformly in the perturbation. -/
theorem exists_norm_gradientDeriv_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A b (R : ℝ), IsConnection A → IsConnection b → 0 < R →
      (∀ a x, ‖b a x‖ ≤ R) → ∀ a x, ‖P.gradientDeriv π A b a x‖ ≤ K * P.norm π * R := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  refine ⟨K, hK0, fun π A b R hA hb hR hbR a x => ?_⟩
  rw [gradientDeriv_eq_tsum P π hA hb, PerturbationFamily.norm]
  refine (tsum_of_norm_bounded (π.2.mul_left (K * R)).hasSum fun i => ?_).trans_eq
    (by rw [tsum_mul_left]; ring)
  have h := hK i A b R hA hb hR hbR 0 a x
  rw [iteratedDeriv_one, pow_one] at h
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

variable [T2Space M]

/-- **The derivative of the gradient in square mean**, uniformly in the perturbation. -/
theorem exists_sqMean_gradientDeriv_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A b, IsConnection A → IsConnection b →
      l2Inner e (P.gradientDeriv π A b) (P.gradientDeriv π A b) ≤
        (K * P.norm π) ^ 2 * l2Inner e b b := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_le P
  obtain ⟨C, hC0, hC⟩ := exists_sqMean_le_of_symmetric e
  refine ⟨C * K, by positivity, fun π A b hA hb => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine (hC (fun c => P.gradientDeriv π A c) (K * P.norm π) (by positivity)
    (fun c hc => isConnection_gradientDeriv P π hA hc)
    (fun b c hb hc => gradientDeriv_add P π hA hb hc)
    (fun r b hb => gradientDeriv_smul P π hA hb r)
    (fun b c hb hc => l2Inner_gradientDeriv_comm P π hA hb hc)
    (fun b S hb hS hbS => hK π A b S hA hb hS hbS) b hb).trans_eq (by ring)

end FarTopology.InstantonClosed

end

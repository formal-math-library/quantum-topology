/-
Shaped 3-2 moves of partition functions that are damped limits.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Moves
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Link
import Canon.Lemmas.StatementNotions.PartitionDistribution.Operations

/-!
# Shaped 3-2 moves of damped limits

For `b + b⁻¹ = Q > 0` the product `exp (πiQ²ℓ/4) Z` is unchanged by leveled shaped 3-2 moves between
triangulations without relative cocycles.

## Main results

* `StatementNotions.IsPartitionDistribution.mul_apply_eq_mul_apply`: leveled 3-2 moves
-/

noncomputable section

open Complex QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap

namespace StatementNotions

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ} {B : X.BoundaryFace ≃ Y.BoundaryFace}

/-- **Leveled 3-2 moves**: `exp (πiℓ/(4ħ)) Z` is unchanged, `1/ħ` being `Q²`. -/
theorem IsPartitionDistribution.mul_apply_eq_mul_apply (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0)
    (hY : ∀ w : Y.Edge → ℤ, IsRelativeCocycle Y w → w = 0) {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} {W : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hZ : IsPartitionDistribution b α Z) (hW : IsPartitionDistribution b β W)
    (h : α.IsThreeTwoMove β ℓ ℓ' B) {φ : 𝓢(X.BoundaryFace → ℝ, ℂ)}
    {ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)} (hψ : ∀ y, ψ y = φ fun s => y (B s)) :
    exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) * Z φ =
      exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) * W ψ := by
  rw [hZ.apply_eq, hW.apply_eq, funext hψ]
  exact Shape.damped_eq_of_isThreeTwoMove hQ hb h (isRigid_iff.2 hX).isNondegenerate
    (isRigid_iff.2 hY).isNondegenerate φ

end StatementNotions

end

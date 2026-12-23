/-
The sum of Aiston's closed curves as a multiple of the power sum.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.SkeinStructure.Interface.PowerSum

/-!
# Aiston's sum in a decorated curve

## Main results

* `SkeinStructure.SlopeRelations.smul_sum_map_closure_crossingWord`: a linear image of `z` times the
  sum of the curves `A_(i,j)`, `i + j + 1 = k`, is `(s^k - s⁻ᵏ)` times the image of `P_k`.
-/

noncomputable section

namespace SkeinStructure.SlopeRelations

open Homfly Homfly.FramedAnnulus EllipticHall Finset

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- **Aiston's sum.**  For `z = s - s⁻¹` and `k > 0`, `z` times the sum of the images of the closed
curves `A_(i,j)` is `(s^k - s⁻ᵏ)` times the image of the power sum `P_k`. -/
theorem smul_sum_map_closure_crossingWord (v s : Kˣ) (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {k : ℕ} (hk : 0 < k) (φ : AnnulusAlgebra v s →ₗ[K] M) :
    ((s : K) - ↑s⁻¹) • ∑ i ∈ range k, φ (FramedAnnulus.closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (crossingWord k i) :) =
      qDiff s k • φ (powerSum v s k) := by
  have hq : qDiff s (k : ℤ) = ((s : K) - ↑s⁻¹) * QuantumGroup.qInt s (k : ℤ) :=
    (QuantumGroup.sub_inv_mul_qInt s (k : ℤ)).symm
  have hne : QuantumGroup.qInt s (k : ℤ) ≠ 0 := fun h =>
    qDiff_ne_zero s hs (Int.natCast_ne_zero.2 hk.ne') (by rw [hq, h, mul_zero])
  rw [powerSum_eq_smul_sum, map_smul, smul_smul, hq, mul_assoc, mul_inv_cancel₀ hne, mul_one,
    map_sum]

end SkeinStructure.SlopeRelations

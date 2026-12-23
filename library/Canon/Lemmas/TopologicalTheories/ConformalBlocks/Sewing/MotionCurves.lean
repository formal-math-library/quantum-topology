/-
The operators of motions at one tensor.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionOperator

/-!
# Operators of motions at a tensor

The operator of a motion sees finitely many coefficients of its series at a given tensor, with
poles of any bound, so along a parameter it is a combination of fixed tensors.

## Main results

* `FarTopology.ConformalBlocks.exists_motionOperator_eq_sum`.
-/

noncomputable section

open scoped TensorProduct
open BordismB CFT Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ} {l : S.points → Weight N K}

/-- A tensor sees finitely many coefficients of the series of a motion. -/
theorem exists_motionOperator_eq_sum (v : StateSpace hN l m) :
    ∃ (w : PointIndex S m → ℤ → StateSpace hN l m) (M : ℤ), ∀ (b hi : ℤ), M ≤ hi →
      ∀ ℓ : PointIndex S m → LaurentSeries ℂ, (∀ i, ∀ k < b, (ℓ i).coeff k = 0) →
        motionOperator hN l ℓ v = ∑ i, ∑ k ∈ Finset.Icc b hi, (ℓ i).coeff k • w i k := by
  classical
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    choose B hB using fun i =>
      exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i) (f i)
    obtain ⟨M, hM⟩ := Finite.exists_le B
    refine ⟨fun i k => -(r • PiTensorProduct.tprod ℂ (Function.update f i
      (sugawaraOperator hN (pointWeight hN l i) (k - 1) (f i)))), M + 1,
      fun b hi hhi ℓ hℓ => ?_⟩
    rw [motionOperator_eq_neg_sum, LinearMap.neg_apply, LinearMap.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [factorMap_seriesOperator_tprod (H := fun j => slModule hN (pointWeight hN l j)) (i := i)
      (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i)) (b := b - 1)
      (fun k hk => by rw [HahnSeries.coeff_single_mul, one_mul]; exact hℓ i _ (by omega)) f
      (N := hi - 1) (fun k hk => hB i k (by linarith [hM i])) r, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ fun k _ => ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k _; simp
    · intro k _; simp
    · rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
      simp only [add_sub_cancel_right, smul_neg]
  | add u v hu hv =>
    obtain ⟨w, M, hw⟩ := hu
    obtain ⟨w', M', hw'⟩ := hv
    refine ⟨w + w', max M M', fun b hi hhi ℓ hℓ => ?_⟩
    rw [map_add, hw b hi (le_trans (le_max_left _ _) hhi) ℓ hℓ,
      hw' b hi (le_trans (le_max_right _ _) hhi) ℓ hℓ]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

end FarTopology.ConformalBlocks

end

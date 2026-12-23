/-
The two matrices of the generator `F` on tensor products of highest weight modules agree.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADO
import Canon.Lemmas.Links3.QuantumGroup.UnrolledIterComul
import Canon.Published3.QuantumInvariant.ADOCoproduct

/-!
# The matrix of `F` on tensor products of highest weight modules

`Canon.ADO.coproductF` gives the entries of the iterated coproduct of the generator `F` by a
formula, for at least one factor.  The official `Published3.ADO.coproductF` is the matrix of the
action of `F` on the tensor product of the modules.

## Main results

* `Published3.Links.ADOCoproduct.official_apply`: the entries of the official matrix.
* `Published3.Links.ADOCoproduct.coproductF_eq`: the two matrices are equal.
-/

namespace Published3.Links.ADOCoproduct

open QuantumGroup QuantumGroup.UnrolledSl2 Published3.ADO
open scoped TensorProduct

/-- An entry of the official matrix is the sum, over the places `i`, of the products of the entries
of `K⁻¹` in the places before `i`, of `F` in the place `i` and of the identity after `i`. -/
theorem official_eq_sum_prod (r : ℕ) {m : ℕ} (α : Fin m → ℂ) (t s : Fin m → Fin r) :
    Published3.ADO.coproductF r α t s = ∑ i : Fin m, ∏ j : Fin m,
      (if j < i then hwKinv r r (α j + r - 1) else if j = i then hwF r else 1) (t j) (s j) := by
  unfold Published3.ADO.coproductF
  rw [UnrolledSl2.iterComul_F, map_sum, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.lift.tprod, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    MultilinearMap.compLinearMap_apply, PiTensorProduct.mapMultilinear_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_repr]
  split_ifs
  · change (typicalModule r (α j)).obj.ρ Kinv (Pi.single (s j) 1) (t j) = _
    rw [highestWeightRep_Kinv, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  · change (typicalModule r (α j)).obj.ρ F (Pi.single (s j) 1) (t j) = _
    rw [highestWeightRep_F, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  · change (typicalModule r (α j)).obj.ρ 1 (Pi.single (s j) 1) (t j) = _
    rw [map_one, Module.End.one_apply, Matrix.one_apply, Pi.single_apply]

/-- The entries of the official matrix: `F` raises one index by one, and the factors before it
contribute the scalars of `K⁻¹`. -/
theorem official_apply (r : ℕ) {m : ℕ} (α : Fin m → ℂ) (t s : Fin m → Fin r) :
    Published3.ADO.coproductF r α t s = ∑ i : Fin m,
      if (t i : ℕ) = s i + 1 ∧ ∀ j, j ≠ i → t j = s j then
        ∏ j ∈ Finset.Iio i, CGP.qPow r (-(α j + r - 1 - 2 * (s j : ℕ))) else 0 := by
  rw [official_eq_sum_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · refine (Finset.prod_subset_one_on_sdiff (Finset.subset_univ _) (fun j hj => ?_)
      fun j hj => ?_).symm
    · have hj' : ¬ j < i := by simpa using hj
      rw [if_neg hj']
      split_ifs with hji
      · rw [hji, hwF, Matrix.of_apply, if_pos h.1]
      · rw [h.2 j hji, Matrix.one_apply_eq]
    · have hj' : j < i := by simpa using hj
      rw [if_pos hj', h.2 j hj'.ne, hwKinv, Matrix.diagonal_apply_eq]
  · rw [not_and_or, not_forall] at h
    rcases h with h | ⟨j, hj⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg (lt_irrefl i), if_pos rfl, hwF, Matrix.of_apply, if_neg h]
    · rw [Classical.not_imp] at hj
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [if_neg hj.1]
      split_ifs
      · rw [hwKinv, Matrix.diagonal_apply_ne _ hj.2]
      · rw [Matrix.one_apply_ne hj.2]

/-- **Agreement.** -/
theorem coproductF_eq (r : ℕ) {n : ℕ} (c : Fin (n + 1) → ℂ) :
    Canon.ADO.coproductF r c = Published3.ADO.coproductF r c := by
  ext t s
  rw [official_apply, Canon.ADO.coproductF, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∀ j, (t j : ℕ) = s j + if j = i then 1 else 0) ↔
      (t i : ℕ) = s i + 1 ∧ ∀ j, j ≠ i → t j = s j := by
    refine ⟨fun h => ⟨by simpa using h i, fun j hj => Fin.ext (by simpa [hj] using h j)⟩,
      fun h j => ?_⟩
    by_cases hj : j = i
    · rw [hj, if_pos rfl, h.1]
    · rw [if_neg hj, h.2 j hj, add_zero]
  simp only [h]
  rfl

end Published3.Links.ADOCoproduct

/-
The L-operators of a module of type one on highest and lowest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.LOperator
import Canon.Lemmas.QuantumGroup.RepFd.TensorLegs

/-!
# The L-operators on extreme vectors

On a weight vector that all `E_i` kill the quasi-R-matrix is the identity when its first leg acts
there, so `L⁺ = (π ⊗ 1) R` sends it to `v ⊗ K_x`; on one that all `F_i` kill the same holds for
`L⁻ = (π ⊗ 1) R₂₁`.

## Main results

* `Uq.rTensor_applyₗ_lPlusOp`, `Uq.rTensor_applyₗ_lMinusOp`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {W : Type*} [AddCommGroup W] [Module k W]

/-- The value of an element of `End W ⊗ X` at `v` is its action on `v ⊗ 1`. -/
theorem rTensor_applyₗ_eq_legEval {X : Type*} [Ring X] [Algebra k X]
    (z : Module.End k W ⊗[k] X) (v : W) :
    (LinearMap.applyₗ (R := k) v).rTensor X z = legEval k W X z (v ⊗ₜ 1) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f c => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

section fixes

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  {X : Type*} [Ring X] [Algebra k X] {ψ₁ ψ₂ : Uq k q R →ₐ[k] Module.End k W ⊗[k] X}
  (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ} (hN : IsLegNilpotent ψ₁ ψ₂ N) {t : W ⊗[k] X}
include hC hq hcomm hN

/-- The inverse of the quasi-R-matrix fixes what the `E_i` of the first leg or the `F_i` of the
second leg kill. -/
theorem legEval_ringInverse_legQuasiSum
    (ht : (∀ i, legEval k W X (ψ₁ (E k q R i)) t = 0) ∨
      ∀ i, legEval k W X (ψ₂ (F k q R i)) t = 0) :
    legEval k W X (Ring.inverse (legQuasiSum ψ₁ ψ₂)) t = t := by
  have hvan : ∀ m, N + 1 ≤ m → legQuasi ψ₁ ψ₂ m = 0 := fun m hm =>
    hN.legQuasi_eq_zero hC hq hcomm (by omega)
  have h : legEval k W X (legQuasiSum ψ₁ ψ₂) t = t := by
    rw [legQuasiSum, finsum_eq_sum_range hvan, Finset.sum_range_succ', legQuasi_zero, map_add,
      map_one, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Module.End.one_apply,
      add_eq_right]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [legQuasi, Words.map_quasiLevel]
    rcases ht with ht | ht
    · exact Words.quasiLevel_apply_eq_zero_of_left (fun i j => (hcomm _ _).map _) ht
        (Nat.succ_ne_zero m)
    · exact Words.quasiLevel_apply_eq_zero_of_right ht (Nat.succ_ne_zero m)
  conv_lhs => rw [← h]
  rw [← Module.End.mul_apply, ← map_mul,
    Ring.inverse_mul_cancel _ (hN.isUnit_legQuasiSum hC hq hcomm), map_one, Module.End.one_apply]

end fixes

variable [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W]
  {π : Uq k q R →ₐ[k] Module.End k W} {χ : Λ → Λ → kˣ} (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π) {x : Λ} {v : W}
include hC hq

/-- `L⁺` sends a weight vector that every `E_i` kills to `v ⊗ K_x`. -/
theorem rTensor_applyₗ_lPlusOp (hv : v ∈ torusWeightSpace χ π x)
    (hE : ∀ i, π (E k q R i) v = 0) :
    (LinearMap.applyₗ (R := k) v).rTensor (Uq k q R) (lPlusOp hχ hπ) = v ⊗ₜ[k] K k q R x := by
  rw [rTensor_applyₗ_eq_legEval, lPlusOp, legRMatrix, map_mul, Module.End.mul_apply,
    legEval_ringInverse_legQuasiSum hC hq (commute_leftLeg π)
      (exists_isLegNilpotent hC hq π).choose_spec.1 (Or.inl fun i => by simp [hE]),
    torusFactor, legEval_torusElement hχ hπ _ hv, mul_one]

/-- `L⁻` sends a weight vector that every `F_i` kills to `v ⊗ K_x`. -/
theorem rTensor_applyₗ_lMinusOp (hv : v ∈ torusWeightSpace χ π x)
    (hF : ∀ i, π (F k q R i) v = 0) :
    (LinearMap.applyₗ (R := k) v).rTensor (Uq k q R) (lMinusOp hχ hπ) = v ⊗ₜ[k] K k q R x := by
  rw [rTensor_applyₗ_eq_legEval, lMinusOp, legRMatrix, map_mul, Module.End.mul_apply,
    legEval_ringInverse_legQuasiSum hC hq (fun a b => (commute_leftLeg π b a).symm)
      (exists_isLegNilpotent hC hq π).choose_spec.2 (Or.inr fun i => by simp [hF]),
    torusFactor, legEval_torusElement hχ hπ _ hv, mul_one]

end Uq

end QuantumGroup

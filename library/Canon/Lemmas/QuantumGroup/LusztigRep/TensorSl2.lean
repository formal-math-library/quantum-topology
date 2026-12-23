/-
The tensor square of the vector representation of quantum `SL₂`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# The tensor square of the vector representation of quantum `SL₂`

The Weyl module `V(1)` of `SL₂` over a commutative ring `k` is `k²` with basis `e₀` of degree
`1` and `e₁` of degree `-1`, where `E e₁ = e₀` and `F e₀ = e₁`.  This file computes the action
of the restricted quantum group on the basis tensors of `V(1) ⊗ V(1)`, through the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`:

* `E (e₁ ⊗ e₀) = q • e₀ ⊗ e₀`, `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`, `E (e₁ ⊗ e₁) = q⁻¹ • e₀ ⊗ e₁ + e₁ ⊗ e₀`
  and `E (e₀ ⊗ e₀) = 0`;
* `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ • e₀ ⊗ e₁`, `F (e₁ ⊗ e₀) = q • e₁ ⊗ e₁`,
  `F (e₀ ⊗ e₁) = e₁ ⊗ e₁` and `F (e₁ ⊗ e₁) = 0`;
* `E^(2) (e₁ ⊗ e₁) = e₀ ⊗ e₀`;
* `K_μ (e₀ ⊗ e₁) = e₀ ⊗ e₁` and `K_μ (e₀ ⊗ e₀) = q ^ ⟨2, μ⟩ • e₀ ⊗ e₀`.

The multiples of `e₀ ⊗ e₀` determine their coefficient
(`QuantumGroup.RestrictedUq.smul_sl2Vect_up_up_injective`).
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- In the vector representation `V(1)` of `SL₂`, `E e₁ = e₀`. -/
theorem sl2Vect_E_single_one :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.E sl2.latticeDatum k q 0 1)
      (Pi.single 1 1 : Fin 2 → k) = (Pi.single 0 1 : Fin 2 → k) := by
  funext a
  refine (sl2.weylRep_E_single k q 1 1 rfl 0 1 a 1).trans ?_
  fin_cases a
  · simp [qBinomial_self]
  · simp

/-- In `V(1)`, `E^(r) e_b = 0` when `b < r`: `E e₀ = 0`, and the divided powers `E^(r)` with
`r ≥ 2` are zero. -/
theorem sl2Vect_E_eq_zero (r : ℕ) (b : Fin 2) (h : (b : ℕ) < r) :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.E sl2.latticeDatum k q 0 r)
      (Pi.single b 1 : Fin 2 → k) = (0 : Fin 2 → k) := by
  funext a
  refine (sl2.weylRep_E_single k q 1 1 rfl 0 r a b).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- In `V(1)`, `F e₀ = e₁`. -/
theorem sl2Vect_F_single_zero :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1 : Fin 2 → k) = (Pi.single 1 1 : Fin 2 → k) := by
  funext a
  refine (sl2.weylRep_F_single k q 1 1 rfl 0 1 a 0).trans ?_
  fin_cases a
  · simp
  · simp [qBinomial_self]

/-- In `V(1)`, `F^(r) e_b = 0` when `1 < b + r`: `F e₁ = 0`, and the divided powers `F^(r)`
with `r ≥ 2` are zero. -/
theorem sl2Vect_F_eq_zero (r : ℕ) (b : Fin 2) (h : 1 < (b : ℕ) + r) :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.F sl2.latticeDatum k q 0 r)
      (Pi.single b 1 : Fin 2 → k) = (0 : Fin 2 → k) := by
  funext a
  refine (sl2.weylRep_F_single k q 1 1 rfl 0 r a b).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- In `V(1)`, `K_μ e₀ = q ^ ⟨1, μ⟩ • e₀`. -/
theorem sl2Vect_K_single_zero (μ : ℤ →+ ℤ) :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.K sl2.latticeDatum k q μ)
      (Pi.single 0 1 : Fin 2 → k) = ((q ^ μ 1 : kˣ) : k) • (Pi.single 0 1 : Fin 2 → k) :=
  sl2.weylRep_K_apply k q 1 1 rfl μ 1 _ (sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k))

/-- In `V(1)`, `K_μ e₁ = q ^ ⟨-1, μ⟩ • e₁`. -/
theorem sl2Vect_K_single_one (μ : ℤ →+ ℤ) :
    sl2.weylRep k q 1 1 rfl (RestrictedUq.K sl2.latticeDatum k q μ)
      (Pi.single 1 1 : Fin 2 → k) = ((q ^ μ (-1) : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) :=
  sl2.weylRep_K_apply k q 1 1 rfl μ (-1) _ (sl2.single_mem_weylDegree k 1 1 (1 : Fin 2) (1 : k))

end ReductiveDatum

namespace RestrictedUq

open ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- In `V(1) ⊗ V(1)`, `E (e₁ ⊗ e₀) = q • e₀ ⊗ e₀`: the factor `q` comes from `K` acting on the
second factor, as `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem tensorRep_sl2Vect_E_down_up :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (q : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : sl2.latticeDatum.root 0 (1 : ℤ) = 1 := rfl
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_single_one, sl2Vect_E_eq_zero k q 1 0 Nat.zero_lt_one, sl2Vect_K_single_zero,
    hroot, zpow_one, tmul_zero, zero_add, tmul_smul]

/-- In `V(1) ⊗ V(1)`, `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`, without a factor. -/
theorem tensorRep_sl2Vect_E_up_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_single_one, sl2Vect_E_eq_zero k q 1 0 Nat.zero_lt_one, zero_tmul, add_zero]

/-- In `V(1) ⊗ V(1)`, `E (e₁ ⊗ e₁) = q⁻¹ • e₀ ⊗ e₁ + e₁ ⊗ e₀`. -/
theorem tensorRep_sl2Vect_E_down_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 +
        Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : sl2.latticeDatum.root 0 (-1 : ℤ) = -1 := rfl
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_single_one, sl2Vect_K_single_one, hroot, zpow_neg, zpow_one, tmul_smul]
  exact add_comm _ _

/-- In `V(1) ⊗ V(1)` the vector `e₀ ⊗ e₀` is a highest weight vector: `E (e₀ ⊗ e₀) = 0`. -/
theorem tensorRep_sl2Vect_E_up_up :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_eq_zero k q 1 0 Nat.zero_lt_one, zero_tmul, tmul_zero, add_zero]

/-- In `V(1) ⊗ V(1)` the vector `e₁ ⊗ e₁` is a lowest weight vector: `F (e₁ ⊗ e₁) = 0`. -/
theorem tensorRep_sl2Vect_F_down_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 := by
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, F_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_F_eq_zero k q 1 1 Nat.one_lt_two, zero_tmul, tmul_zero, add_zero]

/-- In `V(1) ⊗ V(1)`, `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ • e₀ ⊗ e₁`, as
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem tensorRep_sl2Vect_F_up_up :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 +
        ((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : sl2.latticeDatum.root 0 (1 : ℤ) = 1 := rfl
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, F_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_F_single_zero, sl2Vect_K_single_zero, AddMonoidHom.neg_apply, hroot, zpow_neg,
    zpow_one, smul_tmul']
  exact add_comm _ _

/-- In `V(1) ⊗ V(1)`, `F (e₁ ⊗ e₀) = q • e₁ ⊗ e₁`. -/
theorem tensorRep_sl2Vect_F_down_up :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (q : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : (-sl2.latticeDatum.root 0) (-1 : ℤ) = 1 := rfl
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, F_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_F_single_zero, sl2Vect_K_single_one, sl2Vect_F_eq_zero k q 1 1 Nat.one_lt_two,
    hroot, zpow_one, smul_tmul', zero_tmul, add_zero]

/-- In `V(1) ⊗ V(1)`, `F (e₀ ⊗ e₁) = e₁ ⊗ e₁`, without a factor. -/
theorem tensorRep_sl2Vect_F_up_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, F_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_F_single_zero, sl2Vect_F_eq_zero k q 1 1 Nat.one_lt_two, tmul_zero, zero_add]

/-- In `V(1) ⊗ V(1)`, the divided power `E^(2)` sends `e₁ ⊗ e₁` to `e₀ ⊗ e₀`, over every
commutative ring and for every `q`, also when `q + q⁻¹ = 0`. -/
theorem tensorRep_sl2Vect_E_two_down_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 2)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : sl2.latticeDatum.root 0 (1 : ℤ) = 1 := rfl
  have hd : sl2.cartan.d 0 = 1 := rfl
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, zero_mul, pow_zero, one_smul, pow_one, one_mul,
    E_zero, map_one, mul_one, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.map_tmul, Module.End.one_apply, map_mul, Module.End.mul_apply,
    sl2Vect_E_single_one, sl2Vect_E_eq_zero k q 2 1 Nat.one_lt_two, sl2Vect_K_single_zero,
    hroot, zpow_one, tmul_zero, zero_tmul, zero_add, add_zero, tmul_smul,
    Nat.add_one_sub_one, hd, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- In `V(1) ⊗ V(1)` every `K_μ` fixes `e₀ ⊗ e₁`, a vector of degree `0`. -/
theorem tensorRep_sl2Vect_K_up_down (μ : ℤ →+ ℤ) :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (K sl2.latticeDatum k q μ)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [tensorRep_K, TensorProduct.map_tmul, sl2Vect_K_single_zero, sl2Vect_K_single_one,
    smul_tmul_smul, ← Units.val_mul, ← zpow_add, map_neg, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- In `V(1) ⊗ V(1)`, `K_μ (e₀ ⊗ e₀) = q ^ ⟨2, μ⟩ • e₀ ⊗ e₀`. -/
theorem tensorRep_sl2Vect_K_up_up (μ : ℤ →+ ℤ) :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (K sl2.latticeDatum k q μ)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      ((q ^ μ 2 : kˣ) : k) •
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have h2 : μ 2 = μ 1 + μ 1 := by rw [← map_add]; rfl
  rw [tensorRep_K, TensorProduct.map_tmul, sl2Vect_K_single_zero, smul_tmul_smul,
    ← Units.val_mul, ← zpow_add, h2]

/-- A multiple of the basis tensor `e₀ ⊗ e₀` of `k² ⊗ k²` determines its coefficient. -/
theorem smul_sl2Vect_up_up_injective :
    Function.Injective fun c : k =>
      c • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  intro c c' h
  have h1 := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (0 : Fin 2))) h
  simpa using h1

end RestrictedUq

end QuantumGroup

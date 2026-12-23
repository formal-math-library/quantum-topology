/-
Values of the iterated coproducts of the generators of a quantum group.
-/
import Canon.QuantumGroup.IteratedComul
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.PiTensorProduct.Snoc

/-!
# Values of the iterated coproducts `Δ^(ℓ)(E_i)` and `Δ^(ℓ)(F_i)`

The elements `QuantumGroup.Uq.iteratedComulE` and `QuantumGroup.Uq.iteratedComulF` of the tensor
powers of a quantum group for no factor, one factor and two factors, their recursion in the
number of factors, and the comparison for two factors with the coproduct `Uq.comul` of the Hopf
algebra, which is the opposite one.

## Main results

* `PiTensorProduct.finTwoSwap`: the linear map `u₀ ⊗ u₁ ↦ u₁ ⊗ u₀` from the tensor square as a
  `PiTensorProduct` to the tensor square as a `TensorProduct`.
* `QuantumGroup.Uq.iteratedComulE_two`, `iteratedComulF_two`, `iteratedComulE_three`,
  `iteratedComulF_three`: the values for two and three factors.
* `QuantumGroup.Uq.iteratedComulE_succ`, `iteratedComulF_succ`: the recursion.
* `QuantumGroup.Uq.finTwoSwap_iteratedComulE`, `finTwoSwap_iteratedComulF`: the comparison with
  the coproduct of the Hopf algebra.
-/

open scoped TensorProduct

namespace PiTensorProduct

section FinTwo

variable (R : Type*) [CommSemiring R] (A : Type*) [AddCommMonoid A] [Module R A]

/-- The linear map `u₀ ⊗ u₁ ↦ u₁ ⊗ u₀` from the tensor product of the constant family `A` on
`Fin 2` to the tensor product `A ⊗ A`: it exchanges the two factors. -/
noncomputable def finTwoSwap : (⨂[R] _ : Fin 2, A) →ₗ[R] A ⊗[R] A :=
  lift
    { toFun := fun u => u 1 ⊗ₜ[R] u 0
      map_update_add' := by
        intro dec u m a b
        obtain rfl : dec = fun a b => instDecidableEqFin 2 a b := Subsingleton.elim _ _
        fin_cases m
        · simp [TensorProduct.tmul_add]
        · simp [TensorProduct.add_tmul]
      map_update_smul' := by
        intro dec u m c a
        obtain rfl : dec = fun a b => instDecidableEqFin 2 a b := Subsingleton.elim _ _
        fin_cases m
        · simp
        · simp [TensorProduct.smul_tmul'] }

/-- The value of `PiTensorProduct.finTwoSwap` on a pure tensor. -/
theorem finTwoSwap_tprod (u : Fin 2 → A) : finTwoSwap R A (tprod R u) = u 1 ⊗ₜ[R] u 0 := by
  rw [finTwoSwap, lift.tprod]
  rfl

end FinTwo

end PiTensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Without factors, `Δ^(0)(E_i) = 0`. -/
theorem iteratedComulE_zero (i : I) : iteratedComulE k q R 0 i = 0 :=
  Finset.sum_empty

/-- Without factors, `Δ^(0)(F_i) = 0`. -/
theorem iteratedComulF_zero (i : I) : iteratedComulF k q R 0 i = 0 :=
  Finset.sum_empty

/-- For one factor, `Δ^(1)(E_i) = E_i`. -/
theorem iteratedComulE_one (i : I) :
    iteratedComulE k q R 1 i = PiTensorProduct.tprod k fun _ => E k q R i := by
  rw [iteratedComulE, Fin.sum_univ_one]
  congr 1
  funext m
  fin_cases m
  simp

/-- For one factor, `Δ^(1)(F_i) = F_i`. -/
theorem iteratedComulF_one (i : I) :
    iteratedComulF k q R 1 i = PiTensorProduct.tprod k fun _ => F k q R i := by
  rw [iteratedComulF, Fin.sum_univ_one]
  congr 1
  funext m
  fin_cases m
  simp

/-- For two factors, `Δ^(2)(E_i) = E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem iteratedComulE_two (i : I) :
    iteratedComulE k q R 2 i =
      PiTensorProduct.tprod k ![E k q R i, 1] +
        PiTensorProduct.tprod k ![K k q R (R.root i), E k q R i] := by
  rw [iteratedComulE, Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> funext m <;> fin_cases m <;> simp

/-- For two factors, `Δ^(2)(F_i) = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem iteratedComulF_two (i : I) :
    iteratedComulF k q R 2 i =
      PiTensorProduct.tprod k ![F k q R i, K k q R (-R.root i)] +
        PiTensorProduct.tprod k ![1, F k q R i] := by
  rw [iteratedComulF, Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> funext m <;> fin_cases m <;> simp

/-- For three factors, `Δ^(3)(E_i) = E_i ⊗ 1 ⊗ 1 + K_i ⊗ E_i ⊗ 1 + K_i ⊗ K_i ⊗ E_i`. -/
theorem iteratedComulE_three (i : I) :
    iteratedComulE k q R 3 i =
      PiTensorProduct.tprod k ![E k q R i, 1, 1] +
        PiTensorProduct.tprod k ![K k q R (R.root i), E k q R i, 1] +
          PiTensorProduct.tprod k ![K k q R (R.root i), K k q R (R.root i), E k q R i] := by
  rw [iteratedComulE, Fin.sum_univ_three]
  congr 1
  · congr 1 <;> congr 1 <;> funext m <;> fin_cases m <;> simp
  · congr 1
    funext m
    fin_cases m <;> simp

/-- For three factors, `Δ^(3)(F_i) = F_i ⊗ K_i⁻¹ ⊗ K_i⁻¹ + 1 ⊗ F_i ⊗ K_i⁻¹ + 1 ⊗ 1 ⊗ F_i`. -/
theorem iteratedComulF_three (i : I) :
    iteratedComulF k q R 3 i =
      PiTensorProduct.tprod k ![F k q R i, K k q R (-R.root i), K k q R (-R.root i)] +
        PiTensorProduct.tprod k ![1, F k q R i, K k q R (-R.root i)] +
          PiTensorProduct.tprod k ![1, 1, F k q R i] := by
  rw [iteratedComulF, Fin.sum_univ_three]
  congr 1
  · congr 1 <;> congr 1 <;> funext m <;> fin_cases m <;> simp
  · congr 1
    funext m
    fin_cases m <;> simp

/-- For two factors, `Δ^(2)(E_i)` with its factors exchanged is the coproduct of `E_i` in the
Hopf algebra `Uq`, `E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem finTwoSwap_iteratedComulE (i : I) :
    PiTensorProduct.finTwoSwap k (Uq k q R) (iteratedComulE k q R 2 i) =
      Coalgebra.comul (R := k) (E k q R i) := by
  rw [iteratedComulE_two, map_add, PiTensorProduct.finTwoSwap_tprod,
    PiTensorProduct.finTwoSwap_tprod, comul_apply, comul_E, add_comm]
  rfl

/-- For two factors, `Δ^(2)(F_i)` with its factors exchanged is the coproduct of `F_i` in the
Hopf algebra `Uq`, `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem finTwoSwap_iteratedComulF (i : I) :
    PiTensorProduct.finTwoSwap k (Uq k q R) (iteratedComulF k q R 2 i) =
      Coalgebra.comul (R := k) (F k q R i) := by
  rw [iteratedComulF_two, map_add, PiTensorProduct.finTwoSwap_tprod,
    PiTensorProduct.finTwoSwap_tprod, comul_apply, comul_F, add_comm]
  rfl

/-- The recursion `Δ^(ℓ+1)(E_i) = Δ^(ℓ)(E_i) ⊗ 1 + (K_i ⊗ ⋯ ⊗ K_i) ⊗ E_i`. -/
theorem iteratedComulE_succ (l : ℕ) (i : I) :
    iteratedComulE k q R (l + 1) i =
      PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R) (iteratedComulE k q R l i) 1 +
        PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (PiTensorProduct.tprod k fun _ => K k q R (R.root i)) (E k q R i) := by
  rw [iteratedComulE, Fin.sum_univ_castSucc, iteratedComulE, map_sum, LinearMap.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m'
    cases m' using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, if_neg (not_lt.mpr (Fin.le_last _)),
        if_neg (Fin.castSucc_lt_last m).ne']
    | cast j =>
      rw [Fin.snoc_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
  · rw [PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m'
    cases m' using Fin.lastCases with
    | last => rw [Fin.snoc_last, if_neg (lt_irrefl _), if_pos rfl]
    | cast j => rw [Fin.snoc_castSucc, if_pos (Fin.castSucc_lt_last j)]

/-- The recursion `Δ^(ℓ+1)(F_i) = Δ^(ℓ)(F_i) ⊗ K_i⁻¹ + (1 ⊗ ⋯ ⊗ 1) ⊗ F_i`. -/
theorem iteratedComulF_succ (l : ℕ) (i : I) :
    iteratedComulF k q R (l + 1) i =
      PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R) (iteratedComulF k q R l i)
          (K k q R (-R.root i)) +
        PiTensorProduct.snocTensor (fun _ : Fin (l + 1) => Uq k q R)
          (PiTensorProduct.tprod k fun _ => 1) (F k q R i) := by
  rw [iteratedComulF, Fin.sum_univ_castSucc, iteratedComulF, map_sum, LinearMap.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m'
    cases m' using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, if_neg (not_lt.mpr (Fin.le_last _)),
        if_neg (Fin.castSucc_lt_last m).ne']
    | cast j =>
      rw [Fin.snoc_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
  · rw [PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m'
    cases m' using Fin.lastCases with
    | last => rw [Fin.snoc_last, if_neg (lt_irrefl _), if_pos rfl]
    | cast j => rw [Fin.snoc_castSucc, if_pos (Fin.castSucc_lt_last j)]

end Uq

end QuantumGroup

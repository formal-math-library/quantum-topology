/-
The braiding of the R-matrix of quantum `sl₂` on tensors of weight vectors.
-/
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.QuantumGroup.RestrictedQuasiR

/-!
# The R-matrix of quantum `sl₂` on weight vectors

For the Cartan datum of type `A₁` and a unit `s` of a field, the restricted quantum group is
taken at `q = s ^ 2`.  On the tensor of a vector `v` of weight `x` and a vector `u` of weight `y`
of two finite-dimensional modules of type 1 the braiding of the R-matrix along the one-letter
word is

`v ⊗ u ↦ ∑ₜ κₜ [t]! s ^ ((x + 2 t) (y - 2 t)) F^(t) u ⊗ E^(t) v`,

with `κₜ = q ^ (t (t + 1) / 2) (1 - q⁻²) ^ t` (`QuantumGroup.Sl2RMatrix.quasiCoeff`).
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct Finset

variable {k : Type*} [Field k] (s : kˣ)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k W}

/-- In type `A₁` the divided power `E^(j)` sends the vectors of weight `x` to vectors of weight
`x + 2 j`. -/
theorem E_apply_mem_weightSpace_typeA_one {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x)
    (j : ℕ) :
    ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 j) v ∈
      weightSpace ρ fun _ => x + 2 * (j : ℤ) :=
  E_apply_mem_weightSpace hv j

/-- In type `A₁` the divided power `F^(j)` sends the vectors of weight `x` to vectors of weight
`x - 2 j`. -/
theorem F_apply_mem_weightSpace_typeA_one {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x)
    (j : ℕ) :
    ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index) 0 j) v ∈
      weightSpace ρ fun _ => x - 2 * (j : ℤ) :=
  F_apply_mem_weightSpace hv j

/-- The braiding of the R-matrix of quantum `sl₂` at `q = s ^ 2` on the tensor of a vector `v`
of weight `x` and a vector `u` of weight `y` of two finite-dimensional modules of type 1:
`∑ₜ κₜ [t]! s ^ ((x + 2 t) (y - 2 t)) F^(t) u ⊗ E^(t) v`, the sum over `t < N` when the divided
powers `E^(t)`, `t ≥ N`, vanish on the first module. -/
theorem braiding_typeA_one_tmul [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    {x y : ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ fun _ => x)
    (hu : u ∈ weightSpace σ fun _ => y) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] (v ⊗ₜ[k] u) =
      ∑ t ∈ range N,
        (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          qFactorial ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 t) u ⊗ₜ[k]
          ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 t) v) := by
  rw [braiding, rMatrix_singleton_eq_rMatrixAlong, rMatrixAlong]
  simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rw [WeightData.finsum_nat_eq_sum_range _ N]
  · rw [LinearMap.comp_apply, map_mul, Module.End.mul_apply, map_sum, LinearMap.sum_apply, map_sum,
      map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul]
    change _ • (TensorProduct.comm k V W) (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) _
      (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
          (s ^ (CartanDatum.typeA 1).index) 0 t) v ⊗ₜ[k]
        σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k
          (s ^ (CartanDatum.typeA 1).index) 0 t) u)) = _
    rw [endTensorEnd_finsum_weightProj_apply_tmul (CartanDatum.typeA 1) s finite_support_weightProj
      finite_support_weightProj
      (fun x y => ((s ^ (CartanDatum.typeA 1).scaledWeightForm x y : kˣ) : k))
      (E_apply_mem_weightSpace_typeA_one s hv t) (hρ.isCompl_weightSpace _)
      (F_apply_mem_weightSpace_typeA_one s hu t) (hσ.isCompl_weightSpace _), map_smul,
      TensorProduct.comm_tmul, smul_smul, Sl2RMatrix.quasiCoeff_eq,
      CartanDatum.scaledWeightForm_typeA_one]
    rfl
  · intro t ht
    change _ • (ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) 0 t) ⊗ₜ[k] _) = 0
    rw [hN t ht, TensorProduct.zero_tmul, smul_zero]

/-- The braiding of the R-matrix of quantum `sl₂` on the tensor of two weight vectors, with the
powers of `F = F^(1)`: `∑ₜ κₜ s ^ ((x + 2 t) (y - 2 t)) F ^ t u ⊗ E^(t) v`. -/
theorem braiding_typeA_one_tmul_F_pow [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    {x y : ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ fun _ => x)
    (hu : u ∈ weightSpace σ fun _ => y) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] (v ⊗ₜ[k] u) =
      ∑ t ∈ range N,
        (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 1 ^ t) u ⊗ₜ[k]
          ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 t) v) := by
  rw [braiding_typeA_one_tmul s hρ hσ hN hv hu]
  refine sum_congr rfl fun t _ => ?_
  rw [F_one_pow, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul', smul_smul,
    mul_right_comm]

/-- The braiding of the R-matrix of quantum `sl₂` on the tensor of two weight vectors, with the
powers of `E = E^(1)`: `∑ₜ κₜ s ^ ((x + 2 t) (y - 2 t)) F^(t) u ⊗ E ^ t v`. -/
theorem braiding_typeA_one_tmul_E_pow [Module.Finite k V] [Module.Finite k W] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    {x y : ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ fun _ => x)
    (hu : u ∈ weightSpace σ fun _ => y) :
    braiding (CartanDatum.typeA 1) s ρ σ [0] (v ⊗ₜ[k] u) =
      ∑ t ∈ range N,
        (Sl2RMatrix.quasiCoeff ((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) t *
          ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k)) •
        (σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 t) u ⊗ₜ[k]
          ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
            (s ^ (CartanDatum.typeA 1).index) 0 1 ^ t) v) := by
  rw [braiding_typeA_one_tmul s hρ hσ hN hv hu]
  refine sum_congr rfl fun t _ => ?_
  rw [E_one_pow, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, smul_smul,
    mul_right_comm]

/-- Powers of integer powers of the parameter `q = s ^ 2` of type `A₁` are powers of `s`. -/
theorem val_parameter_typeA_one_zpow_pow (z : ℤ) (j : ℕ) :
    ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ z : kˣ) : k) ^ j =
      ((s ^ (2 * z * j) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, parameter_typeA_one, ← zpow_mul, ← zpow_natCast, ← zpow_mul]

/-- Powers of inverses of integer powers of the parameter `q = s ^ 2` of type `A₁` are powers
of `s`. -/
theorem val_parameter_typeA_one_zpow_inv_pow (z : ℤ) (j : ℕ) :
    (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0) ^ z)⁻¹ : kˣ) : k) ^ j =
      ((s ^ (-(2 * z * j)) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, parameter_typeA_one, ← zpow_mul, ← zpow_neg, ← zpow_natCast,
    ← zpow_mul, neg_mul]

/-- Powers of the parameter `q = s ^ 2` of type `A₁` are powers of `s`. -/
theorem val_parameter_typeA_one_pow (j : ℕ) :
    ((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0 : kˣ)) : k) ^ j =
      ((s ^ (2 * (j : ℤ)) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, parameter_typeA_one, ← zpow_natCast, ← zpow_mul]

/-- Powers of the inverse of the parameter `q = s ^ 2` of type `A₁` are powers of `s`. -/
theorem val_parameter_typeA_one_inv_pow (j : ℕ) :
    (((((s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0)⁻¹ : kˣ)) : k) ^ j =
      ((s ^ (-(2 * (j : ℤ))) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, parameter_typeA_one, ← zpow_neg, ← zpow_natCast, ← zpow_mul,
    neg_mul]

end QuantumGroup.RestrictedUq

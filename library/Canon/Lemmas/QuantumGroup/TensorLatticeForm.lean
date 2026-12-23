/-
The integral form of a tensor product of integrable highest weight modules and the Shapovalov form
of the tensor product.
-/
import Canon.QuantumGroup.TensorShapovalov
import Canon.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.PiTensorProduct.Snoc
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.QuantumGroup.CanonicalAction
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.TensorPure
import Canon.Lemmas.QuantumGroup.TensorShapovalov
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.QuantumGroup.TwistedShapovalov

/-!
# Vectors of the integral form `V_λ^ℤ` of a tensor product

Let `W` be a weight lattice, `λ = (λ₁, …, λ_ℓ)` dominant weights and
`V_λ^ℤ = QuantumGroup.IntegrableModule.piTensorIntegralForm W lam hlam` the integral form of the
tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of integrable highest weight modules of the quantum group.
This file collects, for the modules of a weight lattice, the vectors of `V_λ^ℤ` that the tests of
the Shapovalov form on `V_λ^ℤ` use, and the value of the Shapovalov form of the tensor product
at the tensor product of the highest weight vectors.

## Main results

* `QuantumGroup.IntegrableModule.tprod_mem_piTensorIntegralForm`,
  `tprod_vector_mem_piTensorIntegralForm`: pure tensors of integral vectors.
* `QuantumGroup.IntegrableModule.piTensorF_mem_piTensorIntegralForm`,
  `piTensorE_mem_piTensorIntegralForm`, `map_K_root_mem_piTensorIntegralForm`,
  `map_K_neg_root_mem_piTensorIntegralForm`, `smul_mem_piTensorIntegralForm`: stability under
  `F_i`, `E_i`, `K_i`, `K_i⁻¹` and the Laurent polynomials.
* `QuantumGroup.IntegrableModule.tau_F_mem_piTensorIntegralForm`,
  `tau_E_mem_piTensorIntegralForm`: stability under `τ(F_i) = q_i⁻¹ K_i E_i` and
  `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, through the bar-conjugate coproduct.
* `QuantumGroup.IntegrableModule.snocTensor_vector_mem_piTensorIntegralForm`: `x ⊗ v` lies in
  the integral form when `x` does.
* `QuantumGroup.IntegrableModule.span_piTensorIntegralForm`: the integral form spans the tensor
  product over `ℚ(q)`.
* `QuantumGroup.IntegrableModule.piTensorShapovalov_quasiR_tprod_vector`: the tensor product of the
  highest weight vectors has norm `1`.
-/

open scoped TensorProduct

namespace QuantumGroup

open FurtherNotions.TensorBar

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The integral form of the tensor product is stable under the Laurent polynomials in `q` with
integer coefficients, acting as elements of `ℚ(q)`. -/
theorem smul_mem_piTensorIntegralForm {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    (hx : x ∈ Carrier.piTensorIntegralForm C lam) : a • x ∈ Carrier.piTensorIntegralForm C lam := by
  have h := (Carrier.piTensorIntegralForm C lam).smul_mem (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ) hx
  rwa [laurent_smul_eq] at h

/-- The inverse of a power of `q` is a Laurent polynomial in `q` with integer coefficients. -/
theorem inv_X_pow_mem_laurentSubalgebra (n : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ n)⁻¹ ∈ laurentSubalgebra ℤ ℚ := by
  have h := X_zpow_mem_laurentSubalgebra (-(n : ℤ))
  rwa [zpow_neg, zpow_natCast] at h

/-- The integral form of the tensor product is stable under `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem map_opKInv_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)}
    (hx : x ∈ Carrier.piTensorIntegralForm C lam) :
    PiTensorProduct.map (fun m => opKInv C (lam m) i) x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam _ _ (fun y hy => ?_) hx
  rw [PiTensorProduct.map_tprod]
  exact tprod_mem_piTensorIntegralForm C lam fun m => opKInv_mem_integralForm C (lam m) i (hy m)

/-- Tensoring with the highest weight vector of a new last factor sends the integral form of the
first `l` factors into the integral form of the `l + 1` factors. -/
theorem snocTensor_vector_mem_piTensorIntegralForm (lam : Fin (l + 1) → I → ℕ)
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)}
    (hx : x ∈ Carrier.piTensorIntegralForm C fun m : Fin l => lam m.castSucc) :
    PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
        (vector C (lam (Fin.last l))) ∈ Carrier.piTensorIntegralForm C lam := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [PiTensorProduct.snocTensor_tprod]
    refine tprod_mem_piTensorIntegralForm C lam fun m => ?_
    induction m using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact vector_mem_dividedPowerSpan C _ _
    | cast m =>
      rw [Fin.snoc_castSucc]
      exact hy m
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [laurent_smul_eq, map_smul, LinearMap.smul_apply]
    exact smul_mem_piTensorIntegralForm C lam a.2 hy

/-- The bar-conjugate of the `ℓ`-fold quasi-R-matrix fixes the tensor product of the highest weight
vectors. -/
theorem quasiRBar_tprod_vector :
    Carrier.quasiRBar C lam (⨂ₜ[RatFunc ℚ] m, vector C (lam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector C (lam m) := by
  rw [Carrier.quasiRBar]
  refine list_prod_apply_eq_self _ _ fun f hf => ?_
  obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
  rw [canonicalSum_tprod_of_mem_zero C lam m _ _ (vector_mem_weightSpace C (lam m)),
    quasiRBarCoeff_zero, one_smul]

/-- The `ℓ`-fold quasi-R-matrix fixes the tensor product of the highest weight vectors. -/
theorem quasiR_tprod_vector :
    Carrier.quasiR C lam (⨂ₜ[RatFunc ℚ] m, vector C (lam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector C (lam m) :=
  quasiR_tprod_of_vector C lam _ fun _ _ => rfl

/-- The tensor product of the highest weight vectors has norm `1` for the factor-wise
q-Shapovalov form twisted by the bar-conjugate quasi-R-matrix. -/
theorem twistedShapovalov_tprod_vector :
    Carrier.twistedShapovalov C lam (⨂ₜ[RatFunc ℚ] m, vector C (lam m))
      (⨂ₜ[RatFunc ℚ] m, vector C (lam m)) = 1 := by
  change Carrier.piTensorShapovalovFlip C lam (Carrier.quasiRBar C lam _) _ = _
  rw [quasiRBar_tprod_vector, piTensorShapovalovFlip_tprod]
  exact Finset.prod_eq_one fun m _ => shapovalov_vector C (lam m)

end IntegrableModule.RootForm

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- A pure tensor of vectors of the integral forms lies in the integral form of the tensor
product. -/
theorem tprod_mem_piTensorIntegralForm {y : ∀ m, IntegrableModule W (lam m) (hlam m)}
    (hy : ∀ m, y m ∈ integralForm W (lam m) (hlam m)) :
    (⨂ₜ[RatFunc ℚ] m, y m) ∈ piTensorIntegralForm W lam hlam :=
  Submodule.subset_span ⟨y, hy, rfl⟩

/-- The tensor product of the highest weight vectors lies in the integral form. -/
theorem tprod_vector_mem_piTensorIntegralForm :
    (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) ∈ piTensorIntegralForm W lam hlam :=
  RootForm.tprod_vector_mem_piTensorIntegralForm C fun m => labels W (lam m)

/-- The action of a Laurent polynomial on the tensor product is that of the rational function. -/
theorem laurent_smul_eq (a : laurentSubalgebra ℤ ℚ)
    (x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) : a • x = (a : RatFunc ℚ) • x :=
  RootForm.laurent_smul_eq C (fun m => labels W (lam m)) a x

/-- The integral form of the tensor product is stable under the Laurent polynomials in `q` with
integer coefficients, acting as elements of `ℚ(q)`. -/
theorem smul_mem_piTensorIntegralForm {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) : a • x ∈ piTensorIntegralForm W lam hlam :=
  RootForm.smul_mem_piTensorIntegralForm C (fun m => labels W (lam m)) ha hx

/-- The integral form of the tensor product is stable under `F_i`. -/
theorem piTensorF_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    piTensorF W lam hlam i x ∈ piTensorIntegralForm W lam hlam := by
  rw [piTensorF_eq]
  exact RootForm.piTensorF_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i hx

/-- The integral form of the tensor product is stable under `E_i`. -/
theorem piTensorE_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    piTensorE W lam hlam i x ∈ piTensorIntegralForm W lam hlam := by
  rw [piTensorE_eq]
  exact RootForm.piTensorE_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i hx

/-- The integral form of the tensor product is stable under `K_i ⊗ ⋯ ⊗ K_i`, with
`K_i = q ^ (d_i h_i)`. -/
theorem map_K_root_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    PiTensorProduct.map (fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            W.torusDatum (W.torusDatum.root i))) x ∈ piTensorIntegralForm W lam hlam := by
  have hK : (PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum (W.torusDatum.root i))) =
      PiTensorProduct.map fun m => opK C (labels W (lam m)) i :=
    congrArg PiTensorProduct.map (funext fun m =>
      LinearMap.ext (uq_K_root_smul_eq_opK W (lam m) (hlam m) i))
  rw [hK]
  exact RootForm.map_opK_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i hx

/-- The integral form of the tensor product is stable under `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem map_K_neg_root_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    PiTensorProduct.map (fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            W.torusDatum (-W.torusDatum.root i))) x ∈ piTensorIntegralForm W lam hlam := by
  have hK : (PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum (-W.torusDatum.root i))) =
      PiTensorProduct.map fun m => opKInv C (labels W (lam m)) i :=
    congrArg PiTensorProduct.map (funext fun m =>
      LinearMap.ext (uq_K_neg_root_smul_eq_opKInv W (lam m) (hlam m) i))
  rw [hK]
  exact RootForm.map_opKInv_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i hx

/-- The integral form of the tensor product spans the tensor product over `ℚ(q)`. -/
theorem span_piTensorIntegralForm :
    Submodule.span (RatFunc ℚ)
      (piTensorIntegralForm W lam hlam :
        Set (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) = ⊤ :=
  RootForm.span_piTensorIntegralForm C fun m => labels W (lam m)

/-- Tensoring with the highest weight vector of a new last factor sends the integral form of the
first `l` factors into the integral form of the `l + 1` factors. -/
theorem snocTensor_vector_mem_piTensorIntegralForm (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc)}
    (hx : x ∈ piTensorIntegralForm W (fun m => lam m.castSucc) fun m => hlam m.castSucc) :
    PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
        (vector W (lam (Fin.last l)) (hlam (Fin.last l))) ∈ piTensorIntegralForm W lam hlam :=
  RootForm.snocTensor_vector_mem_piTensorIntegralForm C (fun m => labels W (lam m)) hx

/-- The `ℓ`-fold quasi-R-matrix fixes the tensor product of the highest weight vectors. -/
theorem quasiR_tprod_vector :
    quasiR W lam hlam (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) :=
  RootForm.quasiR_tprod_vector C fun m => labels W (lam m)

/-- The tensor product of the highest weight vectors has norm `1` for the Shapovalov form of
the tensor product. -/
theorem piTensorShapovalov_quasiR_tprod_vector :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)))
      (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) = 1 := by
  rw [quasiR_tprod_vector]
  exact (RootForm.piTensorShapovalov_tprod C (fun m => labels W (lam m)) _ _).trans
    (Finset.prod_eq_one fun m _ => RootForm.shapovalov_vector C (labels W (lam m)))

/-- The vector `v ⊗ ⋯ ⊗ F_i v ⊗ ⋯ ⊗ v`, with `F_i` applied to the highest weight vector of the
factor `k`, lies in the integral form of the tensor product. -/
theorem tprod_update_vector_F_smul_mem_piTensorIntegralForm (k : Fin l) (i : I) :
    (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) k
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam k) (hlam k)) m) ∈ piTensorIntegralForm W lam hlam := by
  refine tprod_mem_piTensorIntegralForm W lam hlam fun m => ?_
  by_cases hm : m = k
  · subst hm
    rw [Function.update_self, uq_F_smul_eq_opF]
    exact RootForm.opF_mem_integralForm C (labels W (lam m)) i
      (RootForm.vector_mem_dividedPowerSpan C _ _)
  · rw [Function.update_of_ne hm]
    exact RootForm.vector_mem_dividedPowerSpan C _ _

/-- The integral form of the tensor product is stable under `τ(F_i) = q_i⁻¹ K_i E_i`, through the
coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
theorem tau_F_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i x) ∈
      piTensorIntegralForm W lam hlam :=
  smul_mem_piTensorIntegralForm W lam hlam (RootForm.inv_X_pow_mem_laurentSubalgebra _)
    (map_K_root_mem_piTensorIntegralForm W lam hlam i
      (actE_mem_piTensorIntegralForm W lam hlam i hx))

/-- The integral form of the tensor product is stable under `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem tau_E_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actKInv W lam hlam i (actF W lam hlam i x) ∈
      piTensorIntegralForm W lam hlam :=
  smul_mem_piTensorIntegralForm W lam hlam (RootForm.inv_X_pow_mem_laurentSubalgebra _)
    (map_K_neg_root_mem_piTensorIntegralForm W lam hlam i
      (actF_mem_piTensorIntegralForm W lam hlam i hx))

end IntegrableModule

end QuantumGroup

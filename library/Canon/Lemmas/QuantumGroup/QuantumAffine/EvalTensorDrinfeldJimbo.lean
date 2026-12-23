/-
The product of two evaluation modules of quantum affine sl(2) for the standard coproduct.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorModule
import Canon.QuantumGroup.QuantumAffineModule

/-!
# The product of evaluation modules for the Drinfeld–Jimbo coproduct

At `q = 2` the module of `EvalTensor.hom`, built from the currents, is also the product of the
evaluation modules at `3` and at `1` for the coproduct `Δ e = e ⊗ k + 1 ⊗ e`,
`Δ f = f ⊗ 1 + k⁻¹ ⊗ f` on the generators of both nodes, the node `0` being given by
`x^-_1 k⁻¹` and `k x^+_{-1}`.  The change of basis fixes the extreme vectors and has the middle
block `!![-4, 3; 0, 11/4]`.

## Main results

* `EvalTensor.exists_coproduct_linearEquiv`: the identification.
* `EvalTensor.isTypeOne_evalThree`, `EvalTensor.isTypeOne_factor`,
  `EvalTensor.isTypeOne_product`: the three modules are of type 1.
-/

noncomputable section

open TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuantumAffine.EvalTensor

open Matrix

/-- The evaluation module at `3`. -/
abbrev EvalThree : Type :=
  RepModule (evalEnd CartanDatum.slTwo two three two_sub_inv)

/-- The change of basis from the product for the coproduct to the product by currents. -/
def baseChange : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => if p = r then (if p = (0, 1) then -4 else if p = (1, 0) then 11 / 4 else 1)
    else if p = (0, 1) ∧ r = (1, 0) then 3 else 0

/-- The inverse change of basis. -/
def baseChangeInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => if p = r then (if p = (0, 1) then -1 / 4 else if p = (1, 0) then 4 / 11
    else 1) else if p = (0, 1) ∧ r = (1, 0) then 3 / 11 else 0

/-- The change of basis has a left inverse. -/
theorem baseChangeInv_mul : baseChangeInv * baseChange = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [baseChange, baseChangeInv, Matrix.mul_apply, Fintype.sum_prod_type]
  norm_num

/-- The change of basis has a right inverse. -/
theorem baseChange_mul_inv : baseChange * baseChangeInv = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [baseChange, baseChangeInv, Matrix.mul_apply, Fintype.sum_prod_type] <;>
    norm_num

/-- The change of basis as an equivalence. -/
def pairEquiv : Factor ⊗[ℂ] Factor ≃ₗ[ℂ] Factor ⊗[ℂ] Factor :=
  LinearEquiv.ofLinearMap (pairEnd baseChange) (pairEnd baseChangeInv)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, baseChange_mul_inv, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, baseChangeInv_mul, map_one]; rfl)

/-- The two evaluation modules have one space. -/
def fromThree : EvalThree ≃ₗ[ℂ] Factor :=
  LinearEquiv.refl ℂ (Fin 2 → ℂ)

/-- The identification of the product. -/
def coproductIdent : EvalThree ⊗[ℂ] Factor ≃ₗ[ℂ] Product :=
  ((TensorProduct.congr fromThree (LinearEquiv.refl ℂ Factor)).trans pairEquiv).trans ident

/-- An element acts through the coproduct when its matrix on the product is conjugate to the
matrix of the coproduct. -/
theorem smul_coproductIdent (z : QuantumAffine CartanDatum.slTwo two)
    (a b a' b' : QuantumAffine CartanDatum.slTwo two)
    (h : hom z * baseChange = baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv a ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv b +
        evalRep CartanDatum.slTwo two three two_sub_inv a' ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv b'))
    (v : EvalThree) (w : Factor) :
    z • coproductIdent (v ⊗ₜ w) = coproductIdent ((a • v) ⊗ₜ (b • w) + (a' • v) ⊗ₜ (b' • w)) := by
  have key := LinearMap.congr_fun (congrArg pairEnd h) (fromThree v ⊗ₜ[ℂ] w)
  simp only [map_mul, map_add, Module.End.mul_apply, LinearMap.add_apply, pairEnd_kronecker,
    TensorProduct.map_tmul] at key
  have hφ : ∀ (v : EvalThree) (w : Factor),
      coproductIdent (v ⊗ₜ w) = ident (pairEnd baseChange (fromThree v ⊗ₜ[ℂ] w)) := fun v w => by
    simp only [coproductIdent, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply]
    rfl
  have hz : ∀ u, z • ident u = ident (pairEnd (hom z) u) := fun u => rfl
  have h₃ : ∀ c : QuantumAffine CartanDatum.slTwo two, fromThree (c • v) =
      mat (evalRep CartanDatum.slTwo two three two_sub_inv c) (fromThree v) := fun c => rfl
  have h₁ : ∀ c : QuantumAffine CartanDatum.slTwo two,
      c • w = mat (evalRep CartanDatum.slTwo two 1 two_sub_inv c) w := fun c => rfl
  rw [hφ, hz, key, map_add coproductIdent, hφ, hφ, h₃, h₃, h₁, h₁, map_add ident]

/-- The five clauses of the coproduct, as matrices. -/
theorem coproduct_matrices :
    (hom (x CartanDatum.slTwo two 1 0 0) * baseChange = baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv (x CartanDatum.slTwo two 1 0 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv (k CartanDatum.slTwo two 1 0) +
        evalRep CartanDatum.slTwo two three two_sub_inv 1 ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv (x CartanDatum.slTwo two 1 0 0))) ∧
    (hom (x CartanDatum.slTwo two (-1) 0 0) * baseChange = baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv (x CartanDatum.slTwo two (-1) 0 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv 1 +
        evalRep CartanDatum.slTwo two three two_sub_inv (k CartanDatum.slTwo two (-1) 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv (x CartanDatum.slTwo two (-1) 0 0))) ∧
    (∀ s, hom (k CartanDatum.slTwo two s 0) * baseChange = baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv (k CartanDatum.slTwo two s 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv (k CartanDatum.slTwo two s 0) +
        evalRep CartanDatum.slTwo two three two_sub_inv 0 ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv 0)) ∧
    (hom (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) * baseChange =
      baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv
            (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv (k CartanDatum.slTwo two (-1) 0) +
        evalRep CartanDatum.slTwo two three two_sub_inv 1 ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv
            (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0))) ∧
    (hom (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) * baseChange =
      baseChange *
      (evalRep CartanDatum.slTwo two three two_sub_inv
            (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv 1 +
        evalRep CartanDatum.slTwo two three two_sub_inv (k CartanDatum.slTwo two 1 0) ⊗ₖ
          evalRep CartanDatum.slTwo two 1 two_sub_inv
            (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)))) := by
  refine ⟨?_, ?_, fun s => ?_, ?_, ?_⟩
  all_goals try rcases Int.units_eq_one_or s with rfl | rfl
  all_goals
    simp only [map_mul, map_one, map_zero, hom, evalRep, x, k, lift_mk, freeX, freeK,
      FreeAlgebra.lift_ι_apply, val, evalGen, qPow_two, raising, lowering]
  all_goals ext ⟨a, b⟩ ⟨c, d⟩
  all_goals fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [baseChange, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.vecMul_diagonal,
      Units.val_inv_eq_inv_val] <;> norm_num

/-- **The product of the evaluation modules at `3` and `1`.**  An identification of their tensor
product with the module of `EvalTensor.hom` carries the generators `x^±_{0}`, `k^{±1}`,
`x^-_1 k⁻¹` and `k x^+_{-1}` to their values under the coproduct. -/
theorem exists_coproduct_linearEquiv :
    ∃ φ : EvalThree ⊗[ℂ] Factor ≃ₗ[ℂ] Product, ∀ (v : EvalThree) (w : Factor),
      x CartanDatum.slTwo two 1 0 0 • φ (v ⊗ₜ w) =
        φ ((x CartanDatum.slTwo two 1 0 0 • v) ⊗ₜ (k CartanDatum.slTwo two 1 0 • w) +
          v ⊗ₜ (x CartanDatum.slTwo two 1 0 0 • w)) ∧
      x CartanDatum.slTwo two (-1) 0 0 • φ (v ⊗ₜ w) =
        φ ((x CartanDatum.slTwo two (-1) 0 0 • v) ⊗ₜ w +
          (k CartanDatum.slTwo two (-1) 0 • v) ⊗ₜ (x CartanDatum.slTwo two (-1) 0 0 • w)) ∧
      (∀ s, k CartanDatum.slTwo two s 0 • φ (v ⊗ₜ w) =
        φ ((k CartanDatum.slTwo two s 0 • v) ⊗ₜ (k CartanDatum.slTwo two s 0 • w))) ∧
      (x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) • φ (v ⊗ₜ w) =
        φ (((x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) • v) ⊗ₜ
            (k CartanDatum.slTwo two (-1) 0 • w) +
          v ⊗ₜ ((x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0) • w)) ∧
      (k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) • φ (v ⊗ₜ w) =
        φ (((k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) • v) ⊗ₜ w +
          (k CartanDatum.slTwo two 1 0 • v) ⊗ₜ
            ((k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1)) • w)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := coproduct_matrices
  refine ⟨coproductIdent, fun v w => ⟨?_, ?_, fun s => ?_, ?_, ?_⟩⟩
  · exact (smul_coproductIdent _ _ _ _ _ h1 v w).trans (by rw [one_smul])
  · exact (smul_coproductIdent _ _ _ _ _ h2 v w).trans (by rw [one_smul])
  · exact (smul_coproductIdent _ _ _ _ _ (h3 s) v w).trans (by
      rw [zero_smul (M₀ := QuantumAffine CartanDatum.slTwo two) v, zero_tmul, add_zero])
  · exact (smul_coproductIdent _ _ _ _ _ h4 v w).trans (by rw [one_smul])
  · exact (smul_coproductIdent _ _ _ _ _ h5 v w).trans (by rw [one_smul])

/-- An evaluation module at `q = 2` is of type 1. -/
theorem isTypeOne_eval (a : ℂˣ) :
    IsTypeOne CartanDatum.slTwo two (RepModule (evalEnd CartanDatum.slTwo two a two_sub_inv)) := by
  refine ⟨fun w => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · show Matrix.mulVec (evalRep CartanDatum.slTwo two a two_sub_inv (cHalf _ two 1))
      (w : Fin 2 → ℂ) = w
    simp [evalRep, cHalf, freeC, evalGen]
    exact Matrix.one_mulVec _
  · obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd CartanDatum.slTwo two a two_sub_inv)).surjective w
    have hw : u = ![u 0, 0] + ![0, u 1] := by funext j; fin_cases j <;> simp
    rw [hw, map_add]
    refine add_mem (Submodule.mem_iSup_of_mem (fun _ => 1) ?_)
      (Submodule.mem_iSup_of_mem (fun _ => -1) ?_) <;>
    · intro i
      obtain rfl := Subsingleton.elim i 0
      rw [RepModule.smul_of, ← map_smul, qPow_two]
      congr 1
      show Matrix.mulVec (evalRep CartanDatum.slTwo two a two_sub_inv
        (k CartanDatum.slTwo two 1 0)) _ = _
      funext j
      fin_cases j <;>
        simp [evalRep, k, freeK, evalGen, qPow_two, Matrix.mulVec, Units.val_inv_eq_inv_val]

/-- The evaluation module at `3` is of type 1. -/
theorem isTypeOne_evalThree : IsTypeOne CartanDatum.slTwo two EvalThree :=
  isTypeOne_eval three

/-- The evaluation module at `1` is of type 1. -/
theorem isTypeOne_factor : IsTypeOne CartanDatum.slTwo two Factor :=
  isTypeOne_eval 1

/-- A vector of a weight of the first factor times one of the second has the sum of the weights. -/
theorem ident_mem_weightSpace (y z : Fin 1 → ℤ) {v w : Factor}
    (hv : v ∈ weightSpace CartanDatum.slTwo two Factor y)
    (hw : w ∈ weightSpace CartanDatum.slTwo two Factor z) :
    ident (v ⊗ₜ w) ∈ weightSpace CartanDatum.slTwo two Product (y + z) := by
  intro i
  obtain rfl := Subsingleton.elim i 0
  have hk : k CartanDatum.slTwo two 1 0 • ident (v ⊗ₜ w) =
      ident ((k CartanDatum.slTwo two 1 0 • v) ⊗ₜ (k CartanDatum.slTwo two 1 0 • w)) := by
    show ident (pairEnd (hom (k CartanDatum.slTwo two 1 0)) (v ⊗ₜ w)) = _
    have hkv : ∀ u : Factor, k CartanDatum.slTwo two 1 0 • u =
        mat (evalGen CartanDatum.slTwo two 1 (.inr (.inr (.inl (1, 0))))) u := fun u => by
      change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
        (k CartanDatum.slTwo two 1 0)) (u : Fin 2 → ℂ) = Matrix.mulVec
        (evalGen CartanDatum.slTwo two 1 (.inr (.inr (.inl (1, 0))))) (u : Fin 2 → ℂ)
      rw [evalRep, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
    rw [hkv, hkv]
    simp only [hom, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply, val, pairEnd_kronecker,
      TensorProduct.map_tmul, evalGen]
  rw [hk, hv 0, hw 0, TensorProduct.smul_tmul_smul, map_smul]
  congr 1
  rw [← Units.val_mul, ← zpow_add]
  simp

/-- The product is of type 1. -/
theorem isTypeOne_product : IsTypeOne CartanDatum.slTwo two Product := by
  refine ⟨cHalf_smul, eq_top_iff.2 fun u _ => ?_⟩
  obtain ⟨t, rfl⟩ := ident.surjective u
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add s t hs ht => rw [map_add]; exact add_mem (hs trivial) (ht trivial)
  | tmul v w =>
    have key : ∀ v : Factor, v ∈ ⨆ y : Fin 1 → ℤ, weightSpace CartanDatum.slTwo two Factor y :=
      fun v => isTypeOne_factor.2.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun v => ident (v ⊗ₜ w) ∈ ⨆ y, weightSpace CartanDatum.slTwo two Product y)
      (key v) (fun y v hv => ?_) (by rw [zero_tmul, map_zero]; exact zero_mem _)
      fun a b ha hb => by rw [add_tmul, map_add]; exact add_mem ha hb
    refine Submodule.iSup_induction _
      (motive := fun w => ident (v ⊗ₜ w) ∈ ⨆ y, weightSpace CartanDatum.slTwo two Product y)
      (key w) (fun z w hw => ?_) (by rw [tmul_zero, map_zero]; exact zero_mem _)
      fun a b ha hb => by rw [tmul_add, map_add]; exact add_mem ha hb
    exact Submodule.mem_iSup_of_mem (y + z) (ident_mem_weightSpace y z hv hw)

end QuantumGroup.QuantumAffine.EvalTensor

end

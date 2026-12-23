/-
The operators of the quasi-R-matrix on a tensor product with a last factor split off.
-/
import Canon.Lemmas.QuantumGroup.CanonicalCommutator
import Canon.Lemmas.QuantumGroup.TensorLowerFormula

/-!
# The operators `∑ b⁻ (b*)⁺` and the last tensor factor

For `l + 1` integrable highest weight modules, the operators that make up the quasi-R-matrix
and involve only the first `l` factors act on `x ⊗ y`, with `x` in the tensor product of the
first `l` factors, through `x` alone.  The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` between the first `l`
factors and the last one multiplies `x ⊗ v` by `c_0` when `v` is the highest weight vector.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.canonicalSum_castSucc_snocTensor`: the operator
  `∑_ν c_ν ∑ b⁻ (b*)⁺` at a factor before the last acts on the first `l` factors.
* `QuantumGroup.IntegrableModule.RootForm.canonicalSum_last_snocTensor_vector`: the operator at the last
  factor multiplies `x ⊗ v` by `c_0`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- An operator on a factor before the last acts on `x ⊗ y` through `x`. -/
theorem factorEnd_castSucc_snocTensor (m : Fin l)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m.castSucc)))
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    factorEnd C lam m.castSucc g
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (factorEnd C (fun m => lam m.castSucc) m g x) y := by
  have h := Function.update_comp_eq_of_injective'
    (β := fun m : Fin (l + 1) => Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (fun _ => LinearMap.id) (Fin.castSucc_injective l) m g
  rw [factorEnd_apply, PiTensorProduct.map_snocTensor, factorEnd_apply,
    Function.update_of_ne (Fin.castSucc_lt_last m).ne', LinearMap.id_apply, h]

/-- The action of `f` on the first `r ≤ l` factors through the `F_i` acts on `x ⊗ y` through
`x`. -/
theorem lowerUpTo_snocTensor {r : ℕ} (hr : r ≤ l) (a : LusztigAlgebraB C)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    lowerUpTo C lam r a
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (lowerUpTo C (fun m => lam m.castSucc) r a x) y := by
  obtain ⟨P, rfl⟩ := LusztigAlgebraB.mk_surjective C a
  rw [lowerUpTo_mk, lowerUpTo_mk]
  induction P using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply]
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact lowerGen_snocTensor C lam i hr x y
  | mul P Q hP hQ =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hQ, hP]
  | add P Q hP hQ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hP, hQ, map_add,
      LinearMap.add_apply]

/-- The operator `a⁻ b⁺` at a factor before the last acts on `x ⊗ y` through `x`. -/
theorem lowerRaise_castSucc_snocTensor (m : Fin l)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    lowerRaise C lam m.castSucc t
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (lowerRaise C (fun m => lam m.castSucc) m t x) y := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  | tmul a b =>
    rw [lowerRaise_tmul, lowerRaise_tmul, Module.End.mul_apply, Module.End.mul_apply]
    have h1 : raiseAt C lam m.castSucc b
          (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (raiseAt C (fun m => lam m.castSucc) m b x) y :=
      factorEnd_castSucc_snocTensor C lam m _ x y
    rw [h1]
    exact lowerUpTo_snocTensor C lam m.is_le' a _ y
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht, map_add,
      LinearMap.add_apply]

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` at a factor before the last acts on `x ⊗ y` through
`x`. -/
theorem canonicalSum_castSucc_snocTensor (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    canonicalSum C lam m.castSucc c
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (canonicalSum C (fun m => lam m.castSucc) m c x) y := by
  rw [canonicalSum_apply, canonicalSum_apply]
  have h := map_finsum ((PiTensorProduct.snocTensor (R := RatFunc ℚ)
      (fun m => IntegrableModule.RootForm C (lam m))).flip y)
    (f := fun ν : I →₀ ℕ => c ν • canonicalAction C (fun m => lam m.castSucc) m ν x)
    (finite_support_smul_canonicalAction C (fun m => lam m.castSucc) m c x)
  rw [LinearMap.flip_apply] at h
  rw [h]
  refine finsum_congr fun ν => ?_
  rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, canonicalAction_eq_lowerRaise,
    canonicalAction_eq_lowerRaise, lowerRaise_castSucc_snocTensor]

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` at the last factor multiplies `x ⊗ v` by `c_0`, for `v`
the highest weight vector. -/
theorem canonicalSum_last_snocTensor_vector (c : (I →₀ ℕ) → RatFunc ℚ)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)) :
    canonicalSum C lam (Fin.last l) c
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l)))) =
      c 0 • PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
        (vector C (lam (Fin.last l))) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [map_smul, LinearMap.smul_apply, map_smul, PiTensorProduct.snocTensor_tprod,
      canonicalSum_tprod_of_mem_zero C lam (Fin.last l) c _
        (by rw [Fin.snoc_last]; exact vector_mem_weightSpace C (lam (Fin.last l))), smul_comm]
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hx', smul_add]

end IntegrableModule.RootForm

end QuantumGroup

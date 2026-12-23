/-
The iterated coproducts of the generators of a quantum group on tensor products of modules.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IteratedComul

/-!
# The iterated coproducts on tensor products of integrable modules

The elements `Δ^(2)(E_i)` and `Δ^(2)(F_i)` of the tensor square of the quantum group over `ℚ(q)`
act on the tensor product `V(λ₁) ⊗ V(λ₂)` of two integrable highest weight modules, each tensor
factor on its module.  This file computes the action on `v ⊗ v'` and on `v ⊗ F_i v'` for the
highest weight vectors `v`, `v'`, and deduces that the elements differ from those of the
opposite coproduct.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.iteratedComulF_tprod_vector_two`,
  `iteratedComulE_tprod_update_one`: the two values.
* `QuantumGroup.IntegrableModule.RootForm.iteratedComulE_two_ne_opposite`,
  `iteratedComulF_two_ne_opposite`: the elements of the opposite coproduct are other elements.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- On two factors, `Δ(F_i) (v ⊗ v') = q_i ^ (-⟨h_i, λ₂⟩) • F_i v ⊗ v' + v ⊗ F_i v'` for the
highest weight vectors `v`, `v'`. -/
theorem iteratedComulF_tprod_vector_two (lam : Fin 2 → I → ℕ) (i : I) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
        (Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i)
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i • vector C (lam 0))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • vector C (lam 1))) := by
  rw [F_smul, F_smul]
  exact piTensorF_tprod_vector_two C lam i

/-- On two factors, `Δ(E_i) (v ⊗ F_i v') = q_i ^ ⟨h_i, λ₁⟩ [⟨h_i, λ₂⟩] • v ⊗ v'` for the highest
weight vectors `v`, `v'`. -/
theorem iteratedComulE_tprod_update_one (lam : Fin 2 → I → ℕ) (i : I) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
        (Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) 2 i)
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • vector C (lam 1)))) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 0 i) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹))) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  rw [F_smul]
  exact piTensorE_tprod_update_one C lam i

/-- The element `E_i ⊗ K_i + 1 ⊗ E_i` of the opposite coproduct is not `Δ^(2)(E_i)`: on
`V ⊗ V`, for the module `V` whose highest weight pairs to `1` with every simple coroot, the two
send `v ⊗ F_i v` to different multiples of `v ⊗ v`. -/
theorem iteratedComulE_two_ne_opposite (i : I) :
    Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) 2 i ≠
      PiTensorProduct.tprod (RatFunc ℚ)
          ![Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i,
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)] +
        PiTensorProduct.tprod (RatFunc ℚ)
          ![1, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i] := by
  intro h
  have h1 : piTensorCounit C (fun (_ : Fin 2) (_ : I) => 1)
      (Carrier.piTensorE C (fun (_ : Fin 2) (_ : I) => 1) i
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => vector C fun _ => 1) 1
          (opF C (fun _ => 1) i (vector C fun _ => 1))))) = _ :=
    congrArg (fun u => piTensorCounit C (fun (_ : Fin 2) (_ : I) => 1)
      (PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
            (IntegrableModule.RootForm C ((fun (_ : Fin 2) (_ : I) => 1) m))).toLinearMap) u
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => vector C fun _ => 1) 1
          (opF C (fun _ => 1) i (vector C fun _ => 1)))))) h
  have hq := qInt_ne_zero C (fun _ => 1) i le_rfl
  rw [piTensorE_tprod_update_one, map_add, LinearMap.add_apply, piTensorHomMap₂_lsmul_tprod,
    piTensorHomMap₂_lsmul_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, map_add,
    map_smul, piTensorCounit_tprod, piTensorCounit_tprod, piTensorCounit_tprod,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two] at h1
  simp (config := {decide := true}) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.update_self, ne_eq, Function.update_of_ne, lsmul_E, map_one, opE_vector, map_zero,
    zero_mul, zero_add, Module.End.one_apply, counit_vector, one_mul, mul_one,
    opE_opF_vector, map_smul, smul_eq_mul] at h1
  simp only [mul_one] at hq
  have h3 := mul_right_cancel₀ hq (h1.trans (one_mul _).symm)
  exact LusztigFree.X_pow_ne_one (C.d_pos i).ne' h3

/-- The element `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` of the opposite coproduct is not `Δ^(2)(F_i)`: on
`V ⊗ V`, for the module `V` whose highest weight pairs to `1` with every simple coroot, the two
send `v ⊗ v` to vectors with different coefficients of `F_i v ⊗ v`. -/
theorem iteratedComulF_two_ne_opposite (i : I) :
    Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) 2 i ≠
      PiTensorProduct.tprod (RatFunc ℚ)
          ![Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i, 1] +
        PiTensorProduct.tprod (RatFunc ℚ)
          ![Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i),
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i] := by
  intro h
  have h1 : lowCoeffTwo C (fun (_ : Fin 2) (_ : I) => 1) i
      (Carrier.piTensorF C (fun (_ : Fin 2) (_ : I) => 1) i
        (PiTensorProduct.tprod (RatFunc ℚ) fun _ => vector C fun _ => 1)) = _ :=
    congrArg (fun u => lowCoeffTwo C (fun (_ : Fin 2) (_ : I) => 1) i
      (PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
            (IntegrableModule.RootForm C ((fun (_ : Fin 2) (_ : I) => 1) m))).toLinearMap) u
        (PiTensorProduct.tprod (RatFunc ℚ) fun _ => vector C fun _ => 1))) h
  have hq := qInt_ne_zero C (fun _ => 1) i le_rfl
  rw [piTensorF_tprod_vector_two, map_add, map_smul, lowCoeffTwo_update_zero,
    lowCoeffTwo_update_one, add_zero, smul_eq_mul, map_add, LinearMap.add_apply,
    piTensorHomMap₂_lsmul_tprod, piTensorHomMap₂_lsmul_tprod, PiTensorProduct.map_tprod,
    PiTensorProduct.map_tprod, map_add] at h1
  unfold lowCoeffTwo at h1
  rw [piTensorFunctional_tprod, piTensorFunctional_tprod, Fin.prod_univ_two,
    Fin.prod_univ_two] at h1
  simp (config := {decide := true}) only [Matrix.cons_val_zero, Matrix.cons_val_one, if_true,
    if_false, lsmul_F, lsmul_K_neg_root, map_one, Module.End.one_apply, counit_vector, mul_one,
    lowCoeff_opF_vector, counit_opF, mul_zero, add_zero] at h1
  simp only [mul_one] at hq
  have h3 := mul_right_cancel₀ hq (h1.trans (one_mul _).symm)
  rw [inv_eq_one] at h3
  exact LusztigFree.X_pow_ne_one (C.d_pos i).ne' h3

end IntegrableModule.RootForm

end QuantumGroup

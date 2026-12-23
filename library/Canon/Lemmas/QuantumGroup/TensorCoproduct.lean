/-
The generators on a tensor product of two integrable modules and the coproduct of the quantum
group.
-/
import Canon.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.TensorLower

/-!
# `E_i` and `F_i` on `V(λ₁) ⊗ V(λ₂)` through the coproduct of `U_q(𝔤)`

The quantum group `QuantumGroup.Uq` over `ℚ(q)` acts on each integrable module `V(λ)` by the
representation `QuantumGroup.IntegrableModule.rep`.  Its Hopf algebra structure
`QuantumGroup.Uq.hopfAlgebra` has the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`; the opposite coproduct is `E_i ↦ E_i ⊗ 1 + K_i ⊗ E_i`,
`F_i ↦ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.  Here the operators `Carrier.piTensorE C lam i` and
`Carrier.piTensorF C lam i`
on a tensor product of two modules are identified with the action of the coproducts of the
generators, for the opposite coproduct.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.oppositeTensorRep`: the action of `U_q(𝔤) ⊗ U_q(𝔤)` on
  `V(λ₁) ⊗ V(λ₂)` in which the first tensor factor acts on `V(λ₂)` and the second on `V(λ₁)`.

## Main results

* `oppositeTensorRep_comul_E`, `oppositeTensorRep_comul_F`: the coproducts of `E_i` and `F_i` act
  as `Carrier.piTensorE C lam i` and `Carrier.piTensorF C lam i`.
* `oppositeTensorRep_tmul_rootLattice`: for the root lattice datum the two tensor factors act
  through the module structures of `V(λ₁)` and `V(λ₂)` over `QuantumGroup.Uq`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
  (lam : Fin 2 → I → ℕ) (wt : Fin 2 → Λ →+ ℤ)
  (hwt : ∀ m i, wt m (R.root i) = (C.d i : ℤ) * lam m i)

/-- The operator of an element of `U_q(𝔤) ⊗ U_q(𝔤)` on `V(λ₁) ⊗ V(λ₂)` in which the second
tensor factor acts on `V(λ₁)` and the first on `V(λ₂)`; composed with the coproduct `Uq.comul`,
it is the action of `U_q(𝔤)` on the tensor product through the opposite coproduct. -/
noncomputable def oppositeTensorRep :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R ⊗[RatFunc ℚ]
        Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin 2, IntegrableModule.RootForm C (lam m)) :=
  TensorProduct.lift ((LinearMap.mul (RatFunc ℚ) _).compl₁₂
    (factorEnd C lam 1 ∘ₗ (rep C (lam 1) R (hwt 1)).toLinearMap)
    (factorEnd C lam 0 ∘ₗ (rep C (lam 0) R (hwt 0)).toLinearMap))

/-- The operator of `u ⊗ u'` is the tensor product of the operator of `u'` on `V(λ₁)` and of
the operator of `u` on `V(λ₂)`. -/
theorem oppositeTensorRep_tmul
    (u u' : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) :
    oppositeTensorRep C R lam wt hwt (u ⊗ₜ[RatFunc ℚ] u') =
      PiTensorProduct.map fun m : Fin 2 =>
        rep C (lam m) R (hwt m) (if m = 0 then u' else u) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [oppositeTensorRep, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mul_apply',
    LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorEnd_tprod,
    PiTensorProduct.map_tprod]
  congr 1
  funext m
  fin_cases m <;> simp

/-- On two factors, `E_i` is the operator of the coproduct of `E_i`, for the coproduct opposite
to `Uq.comul`: `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem oppositeTensorRep_comul_E (i : I) :
    oppositeTensorRep C R lam wt hwt
        (Coalgebra.comul (R := RatFunc ℚ) (Uq.E (RatFunc ℚ) _ R i)) =
      Carrier.piTensorE C lam i := by
  rw [Uq.comul_apply, Uq.comul_E, map_add, oppositeTensorRep_tmul, oppositeTensorRep_tmul,
    piTensorE_eq_sum_ite, Fin.sum_univ_two, add_comm]
  congr 1
  · congr 1
    funext m
    fin_cases m <;> simp
  · congr 1
    funext m
    fin_cases m <;> simp [opTorus_root C _ R (hwt _)]

/-- On two factors, `F_i` is the operator of the coproduct of `F_i`, for the coproduct opposite
to `Uq.comul`: `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem oppositeTensorRep_comul_F (i : I) :
    oppositeTensorRep C R lam wt hwt
        (Coalgebra.comul (R := RatFunc ℚ) (Uq.F (RatFunc ℚ) _ R i)) =
      Carrier.piTensorF C lam i := by
  rw [Uq.comul_apply, Uq.comul_F, map_add, oppositeTensorRep_tmul, oppositeTensorRep_tmul,
    piTensorF_eq_sum_ite, Fin.sum_univ_two, add_comm]
  congr 1
  · congr 1
    funext m
    fin_cases m <;> simp [opTorus_neg_root C _ R (hwt _)]
  · congr 1
    funext m
    fin_cases m <;> simp

/-- For the root lattice datum, the operator of `u ⊗ u'` is the tensor product of the action of
`u'` on the module `V(λ₁)` and of the action of `u` on the module `V(λ₂)`. -/
theorem oppositeTensorRep_tmul_rootLattice (lam : Fin 2 → I → ℕ)
    (u u' : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) :
    oppositeTensorRep C (RootDatum.rootLattice C) lam (fun m => rootWeight C (lam m))
        (fun m => rootWeight_root C (lam m)) (u ⊗ₜ[RatFunc ℚ] u') =
      PiTensorProduct.map fun m : Fin 2 =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))
          (if m = 0 then u' else u) :=
  oppositeTensorRep_tmul C _ lam _ _ u u'

end IntegrableModule.RootForm

end QuantumGroup

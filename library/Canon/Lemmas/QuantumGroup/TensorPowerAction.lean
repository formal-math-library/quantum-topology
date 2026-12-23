/-
The tensor product of integrable highest weight modules as a module over the quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IteratedComulHom

/-!
# The action of `U_q(𝔤)` on a tensor product of modules `V(λ_m)`

The tensor power of the quantum group `QuantumGroup.Uq` over `ℚ(q)` acts on the tensor product
of a family of integrable highest weight modules `V(λ_m)`, each tensor factor on its module, by
a homomorphism of algebras (`tensorPowerAct`).  Composed with the iterated coproduct
`Uq.iteratedComul` it makes the tensor product a module over `U_q(𝔤)`, on which `E_i` and `F_i`
act by the operators `Carrier.piTensorE` and `Carrier.piTensorF`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.tensorPowerAct`, `tensorPowerAct_apply`: the action of the
  tensor power as a homomorphism of algebras.
* `QuantumGroup.IntegrableModule.RootForm.existsUnique_algHom_piTensorE_piTensorF`: the homomorphism
of
  algebras from `U_q(𝔤)` to the endomorphisms of the tensor product with the values
  `Carrier.piTensorE`, `Carrier.piTensorF` and `K_μ ⊗ ⋯ ⊗ K_μ` on the generators exists and is
  unique.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The multilinear map sending elements `u₁, …, u_ℓ` of `U_q(𝔤)` to the operator
`u₁ ⊗ ⋯ ⊗ u_ℓ` of the tensor product of the modules `V(λ_m)`. -/
noncomputable def tensorPowerActMultilinear :
    MultilinearMap (RatFunc ℚ)
      (fun _ : Fin l => Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C))
      (Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m))) :=
  (PiTensorProduct.mapMultilinear (RatFunc ℚ) (fun m => IntegrableModule.RootForm C (lam m))
    (fun m => IntegrableModule.RootForm C (lam m))).compLinearMap fun m =>
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap

/-- The value of `tensorPowerActMultilinear`: the tensor product of the actions of the `u_m`. -/
theorem tensorPowerActMultilinear_apply
    (u : Fin l → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) :
    tensorPowerActMultilinear C lam u =
      PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)) (u m) :=
  rfl

/-- The action of the tensor power of `U_q(𝔤)` on the tensor product of the modules `V(λ_m)`,
each tensor factor on its module, as a homomorphism of algebras. -/
noncomputable def tensorPowerAct :
    (⨂[RatFunc ℚ] _ : Fin l, Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :=
  PiTensorProduct.liftAlgHom (tensorPowerActMultilinear C lam)
    (by
      rw [tensorPowerActMultilinear_apply]
      simp only [Pi.one_apply, map_one]
      exact PiTensorProduct.map_one)
    (fun u v => by
      rw [tensorPowerActMultilinear_apply, tensorPowerActMultilinear_apply,
        tensorPowerActMultilinear_apply, ← PiTensorProduct.map_mul]
      simp only [Pi.mul_apply, map_mul])

/-- The homomorphism `tensorPowerAct` is the action of the tensor power of `U_q(𝔤)` through
which the operators `Carrier.piTensorE` and `Carrier.piTensorF` are defined. -/
theorem tensorPowerAct_apply
    (x : ⨂[RatFunc ℚ] _ : Fin l, Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)) :
    tensorPowerAct C lam x =
      PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))).toLinearMap)
              x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    rw [map_smul, map_smul, piTensorHomMap₂_lsmul_tprod, tensorPowerAct,
      PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      tensorPowerActMultilinear_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The tensor product of the modules `V(λ_m)` is a module over `U_q(𝔤)`: there is exactly one
homomorphism of algebras from `U_q(𝔤)` to the endomorphisms of the tensor product that sends
`E_i`, `F_i` to the operators `Carrier.piTensorE`, `Carrier.piTensorF` and `K_μ` to the tensor
product of the
actions of `K_μ` on the factors. -/
theorem existsUnique_algHom_piTensorE_piTensorF :
    ∃! ρ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)),
      (∀ i, ρ (Uq.E (RatFunc ℚ) _ _ i) = Carrier.piTensorE C lam i) ∧
        (∀ i, ρ (Uq.F (RatFunc ℚ) _ _ i) = Carrier.piTensorF C lam i) ∧
          ∀ μ, ρ (Uq.K (RatFunc ℚ) _ _ μ) =
            PiTensorProduct.map fun m =>
              Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))
                (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                  (RootDatum.rootLattice C) μ) := by
  have hE : ∀ i, (tensorPowerAct C lam).comp (Uq.iteratedComul (RatFunc ℚ) _ _ l)
      (Uq.E (RatFunc ℚ) _ _ i) = Carrier.piTensorE C lam i := fun i => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_E, tensorPowerAct_apply]
    rfl
  have hF : ∀ i, (tensorPowerAct C lam).comp (Uq.iteratedComul (RatFunc ℚ) _ _ l)
      (Uq.F (RatFunc ℚ) _ _ i) = Carrier.piTensorF C lam i := fun i => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_F, tensorPowerAct_apply]
    rfl
  have hK : ∀ μ, (tensorPowerAct C lam).comp (Uq.iteratedComul (RatFunc ℚ) _ _ l)
      (Uq.K (RatFunc ℚ) _ _ μ) = PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) μ) := fun μ => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_K, tensorPowerAct_apply,
      piTensorHomMap₂_lsmul_tprod]
  refine ⟨_, ⟨hE, hF, hK⟩, ?_⟩
  rintro ρ ⟨hE', hF', hK'⟩
  exact Uq.hom_ext (fun i => (hE' i).trans (hE i).symm) (fun i => (hF' i).trans (hF i).symm)
    (fun μ => (hK' μ).trans (hK μ).symm)

end IntegrableModule.RootForm

end QuantumGroup

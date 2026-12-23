/-
The matrix of the double braiding over the algebra of differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantFunctoriality

/-!
# The operator of the matrix `B_W`

On a module `M` over Jordan's algebra of differential operators `D_U` the matrix `B_W` acts as an
operator on `W ⊗ M`.  It is the double braiding of `W` with `M`, a module over `U`.

## Main results

* `Hopf.RibbonCompletion.DiffOp.actOn_matB`: `B_W` acts as the double braiding.
-/

open TensorProduct

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

/-- **The matrix `B_W` acts as the double braiding.**  Let `M` be a module over `D_U` and let `ι` be
a homomorphism of `U`-modules to `M` from a module `N` with a braiding.  Then `B_W` acts on the
image of `W ⊗ N` in `W ⊗ M` as the double braiding of `W` with `N`. -/
theorem actOn_matB {M : Type*} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M)
    {W N : FDRep k U} (hW : 𝓡.category W) (hN : 𝓡.category N) {ι : N.V →ₗ[k] M}
    (hι : ∀ x v, ι (N.ρ x v) = α (ofU 𝓡 x) (ι v)) :
    actOn k W.V 𝓡.DiffOp α (matB 𝓡 W hW) ∘ₗ ι.lTensor W.V =
      ι.lTensor W.V ∘ₗ 𝓡.braiding N W hN hW ∘ₗ 𝓡.braiding W N hW hN := by
  have h₁ (t : Module.End k W.V ⊗[k] U) :
      actOn k W.V 𝓡.DiffOp α (Algebra.TensorProduct.map (AlgHom.id k _) (ofU 𝓡) t) =
        actOn k W.V U (α.comp (ofU 𝓡)) t := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul f x => rfl
  have h₂ : actOn k W.V U N.ρ (𝓡.monodromy W hW) =
      𝓡.braiding N W hN hW ∘ₗ 𝓡.braiding W N hW hN := by
    rw [monodromy, map_mul, (LOperators.eq_lMinus_iff W hW _).1 rfl N hN,
      (LOperators.eq_lPlus_iff W hW _).1 rfl N hN]
    rfl
  rw [matB_eq, h₁, ← h₂]
  exact (actOn_comp_lTensor N.ρ (α.comp (ofU 𝓡)) (fun x => LinearMap.ext (hι x)) _).symm

end Hopf.RibbonCompletion.DiffOp

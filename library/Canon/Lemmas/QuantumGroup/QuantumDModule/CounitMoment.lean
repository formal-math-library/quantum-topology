/-
Modules over `D_U` on which the adjoint action is by the counit.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.CounitLeg
import Canon.Lemmas.QuantumGroup.QuantumDModule.FactorizableMoment
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Modules on which the adjoint action is by the counit

Let `U` be a finite-dimensional factorizable ribbon Hopf algebra and `M` a module over `D_U` on
which `ν² B A⁻¹ B⁻¹ A = 1`.  Then the adjoint action of `U` on `M` is by the counit
(`Hopf.RibbonCompletion.adjoint_eq_counit`), and the invariants of a module `Z` over `U` are
invariant next to every vector of `M` (`Hopf.RibbonCompletion.tmul_mem_momentInvariants`).
-/

open TensorProduct

universe u

namespace Hopf.RibbonCompletion

section General

variable {k U M : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]
  {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}

/-- Where `U'` acts on `M` by the counit, the invariants of `Z` are invariant next to every vector
of `M`. -/
theorem tmul_mem_momentInvariants
    (h : ∀ x : (locallyFinitePart k U).1, σ x = algebraMap k _ (Coalgebra.counit (x : U)))
    {Z : FDRep k U} {z : Z.V} (hz : ∀ x, Z.ρ x z = (Coalgebra.counit x : k) • z) (m : M) :
    z ⊗ₜ[k] m ∈ momentInvariants σ Z := fun x => by
  have e : ∀ t : U ⊗[k] (locallyFinitePart k U).1, Module.endTensorEndAlgHom (R := k) (S := k)
      (A := k) (Algebra.TensorProduct.map Z.ρ σ t) (z ⊗ₜ[k] m) =
        z ⊗ₜ[k] σ (TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ t)) m :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, tmul_add, hp, hq]
      | tmul u y => simp [Module.endTensorEndAlgHom_apply, hz, smul_tmul']
  refine (e _).trans ((congrArg (fun y => z ⊗ₜ[k] σ y m)
    (LinearMap.congr_fun (locallyFinitePart k U).2.1.counit_coact x)).trans ?_)
  rw [LinearMap.id_apply, h, Module.algebraMap_end_apply, tmul_smul]

end General

variable {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]
  {𝓡 : RibbonCompletion k U} [𝓡.LOperators] {M : Type*} [AddCommGroup M] [Module k M]
  {α : 𝓡.DiffOp →ₐ[k] Module.End k M}

/-- Where `ν² B A⁻¹ B⁻¹ A = 1` the adjoint action is by the counit. -/
theorem adjoint_eq_counit (hF : 𝓡.IsFactorizable)
    (h : ∀ W hW, 𝓡.momentMatrix W hW
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α (DiffOp.matA 𝓡 W hW))
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α (DiffOp.matB 𝓡 W hW)) = 1)
    (x : (locallyFinitePart k U).1) :
    α (DiffOp.adjoint 𝓡 x) = algebraMap k _ (Coalgebra.counit (x : U)) := by
  obtain ⟨W, hW, ω, hx⟩ := exists_eq_entry_monodromy hF (x : U)
  have hU : IsUnit (DiffOp.matA 𝓡 W hW) ∧ IsUnit (DiffOp.matB 𝓡 W hW) := by
    rw [← (DiffOp.map_ofEllipticDouble W hW).1, ← (DiffOp.map_ofEllipticDouble W hW).2]
    exact ⟨((EllipticDouble.isFusionFamily_matA 𝓡).isUnit W hW).map _,
      ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit W hW).map _⟩
  rw [DiffOp.adjoint_entry hx, hx, counit_entry_monodromy]
  refine (lid_rTensor_lTensor ω α.toLinearMap _).symm.trans ?_
  rw [← map_id_eq_lTensor, map_momentMatrix α hW hU.1 hU.2, h W hW]
  simp [Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]

end Hopf.RibbonCompletion

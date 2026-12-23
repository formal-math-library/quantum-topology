/-
The elliptic braid group acts on the invariants of the adjoint action.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointCommute
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.ClosedTorusAction

/-!
# The elliptic braid group on invariants of the adjoint action

Let `U` be a ribbon Hopf algebra with L-operators, `V` a module of its class and `M` a module over
Jordan's algebra `D_U`, on which `U'` acts by the adjoint action.  The elliptic braid group acts on
the invariants of `V^{⊗ (n + 1)} ⊗ M` by Jordan's operators
(`Hopf.RibbonCompletion.DiffOp.exists_torusAction`).
-/

open TensorProduct EllipticBraid

namespace Hopf.RibbonCompletion.DiffOp

variable {k U M : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]
  {𝓡 : RibbonCompletion k U} [𝓡.LOperators] {V : FDRep k U} (hV : 𝓡.category V)
  (α : 𝓡.DiffOp →ₐ[k] Module.End k M)

/-- The adjoint action of `U'` on `V ⊗ M` commutes with `∂_A` and `∂_B`. -/
theorem commute_momentAction_adjoint (x : (locallyFinitePart k U).1) :
    Commute (momentAction (α.comp (adjoint 𝓡)) V x)
        (actOn k V.V 𝓡.EllipticDouble (restrict 𝓡 α) (EllipticDouble.matA 𝓡 V hV)) ∧
      Commute (momentAction (α.comp (adjoint 𝓡)) V x)
        (actOn k V.V 𝓡.EllipticDouble (restrict 𝓡 α) (EllipticDouble.matB 𝓡 V hV)) := by
  obtain ⟨eA, eB⟩ := map_ofEllipticDouble V hV (𝓡 := 𝓡)
  have e : ∀ t : U ⊗[k] (locallyFinitePart k U).1, Module.endTensorEndAlgHom (R := k) (S := k)
      (A := k) (Algebra.TensorProduct.map V.ρ (α.comp (adjoint 𝓡)) t) =
        actOn k V.V 𝓡.DiffOp α (Algebra.TensorProduct.map V.ρ (adjoint 𝓡) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u y => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have r : ∀ t, actOn k V.V 𝓡.EllipticDouble (restrict 𝓡 α) t = actOn k V.V 𝓡.DiffOp α
      (Algebra.TensorProduct.map (AlgHom.id k _) (ofEllipticDouble 𝓡) t) := fun t =>
    congrArg (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (map_restrict α t)
  obtain ⟨hA, hB⟩ := commute_adjoint V hV x (𝓡 := 𝓡)
  rw [r, r, eA, eB]
  have h := e ((locallyFinitePart k U).2.1.coact x)
  exact ⟨(congrArg (Commute · _) h).mpr (hA.map (actOn k V.V 𝓡.DiffOp α)),
    (congrArg (Commute · _) h).mpr (hB.map (actOn k V.V 𝓡.DiffOp α))⟩

/-- **Jordan's operators give an action** of the elliptic braid group on the invariants. -/
theorem exists_torusAction (n : ℕ) :
    ∃ ρ : TorusBraidGroup (n + 1) →*
        (momentInvariants (α.comp (adjoint 𝓡)) (tensorPower V (n + 1)) ≃ₗ[k]
          momentInvariants (α.comp (adjoint 𝓡)) (tensorPower V (n + 1))),
      (∀ i z, (ρ (TorusBraidGroup.T i) z).1 = 𝓡.braidOperator M V hV (n + 1) (n - 1 - i) z.1) ∧
      (∀ z, (ρ (TorusBraidGroup.X 0) z).1 = lastFactorOperator α V n (matA 𝓡 V hV) z.1) ∧
      ∀ z, (ρ (TorusBraidGroup.Y 0) z).1 = lastFactorOperator α V n (matB 𝓡 V hV) z.1 := by
  have hval : ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        (α.comp (adjoint 𝓡)).toLinearMap.lTensor _ t =
          (restrict 𝓡 α).toLinearMap.lTensor _
            (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)) :=
    fun W hW t ht => by
    obtain ⟨eA, eB⟩ := map_ofEllipticDouble W hW (𝓡 := 𝓡)
    have h := adjoint_monodromy W hW ht
    rw [← eA, ← eB, ← map_momentMatrix _ hW ((EllipticDouble.isFusionFamily_matA 𝓡).isUnit W hW)
      ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit W hW)] at h
    rw [← map_id_eq_lTensor, ← map_id_eq_lTensor, map_restrict, ← h, ← map_id_eq_lTensor,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp]
  obtain ⟨ρ, hρ⟩ := exists_closedTorus_action hval (commute_momentAction_adjoint hV α) n
  obtain ⟨eA, eB⟩ := lastFactorOperator_ofEllipticDouble α V hV n
  exact ⟨ρ, fun i z => (hρ z).1 i, fun z => (hρ z).2.1.trans (LinearMap.congr_fun eA _),
    fun z => (hρ z).2.2.trans (LinearMap.congr_fun eB _)⟩

end Hopf.RibbonCompletion.DiffOp

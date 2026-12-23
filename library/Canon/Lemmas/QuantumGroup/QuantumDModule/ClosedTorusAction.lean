/-
The braid group of the closed torus on invariants of quantum D-modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.ClosedTorusRelation
import Canon.Topology.EllipticBraid.Presentation

/-!
# The action of the braid group of the closed torus

Let `M` be a module over `D_q(U)` with an action of `U'` that commutes with the matrices `A_V`,
`B_V` and takes `(ρ_W ⊗ id)(R₂₁ R)` to `ν² B A⁻¹ B⁻¹ A`.  The relation that closes the torus holds
on the invariants, so the braid group of the torus acts on them
(`Hopf.RibbonCompletion.exists_closedTorus_action`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators] {M : Type*} [AddCommGroup M] [Module k M]
  {α : 𝓡.EllipticDouble →ₐ[k] Module.End k M}
  {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}

open EllipticBraid in
/-- **The braid group of the torus acts on the invariants**, numbering the factors from `M`. -/
theorem exists_closedTorus_action
    (hval : ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        σ.toLinearMap.lTensor _ t = α.toLinearMap.lTensor _
          (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)))
    {V : FDRep k U} {hV : 𝓡.category V}
    (hσ : ∀ x, Commute (momentAction σ V x)
        (actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matA 𝓡 V hV)) ∧
      Commute (momentAction σ V x)
        (actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 V hV))) (n : ℕ) :
    let I := momentInvariants σ (tensorPower V (n + 1))
    ∃ ρ : TorusBraidGroup (n + 1) →* (I ≃ₗ[k] I), ∀ z : I,
      (∀ i : Fin (n + 1 - 1), (ρ (TorusBraidGroup.T i) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          𝓡.braidOperator M V hV (n + 1) (n - 1 - i) z) ∧
        (ρ (TorusBraidGroup.X 0) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (EllipticDouble.matA 𝓡 V hV) z ∧
        (ρ (TorusBraidGroup.Y 0) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (EllipticDouble.matB 𝓡 V hV) z := by
  intro I
  obtain ⟨T, A, B, hrel, hT, hA, hB⟩ := exists_genRel_momentInvariants hσ n
  obtain ⟨ρ, hρT, hρX, hρY⟩ :=
    hrel.exists_torusBraidGroup_hom (commutator_eq_pointLoop
      (fun W Z hW hZ _ hz => momentOperator_apply_of_mem W Z hW hZ (hval W hW) hz)
        V hV n T A B hrel hT hA hB)
  refine ⟨ρ, fun z => ⟨fun i => ?_, ?_, ?_⟩⟩
  · rw [hρT]; exact hT _ z
  · rw [hρX]; exact hA z
  · rw [hρY]; exact hB z

end Hopf.RibbonCompletion

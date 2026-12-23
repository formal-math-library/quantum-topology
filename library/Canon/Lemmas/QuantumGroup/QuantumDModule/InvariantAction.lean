/-
The action of the elliptic braid group on invariants of a quantum D-module.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Loops
import Canon.Lemmas.QuantumGroup.QuantumDModule.ClosedTorusRelation

/-!
# The elliptic braid group on invariants

For a module over the algebra of quantum differential operators the operators `∂_A`, `∂_B` are
invertible and commute with the action of `U'` (`EllipticDouble.isUnit_actOn_commute`), and the
braid group of the punctured torus acts on the invariants of `V^{⊗ (n + 1)} ⊗ M`. If the moment
operators are `1` on invariants, that of the closed torus does
(`EllipticDouble.exists_torusBraidGroup_action`).
-/

open TensorProduct FurtherNotions.QuantumDModule FurtherTheory.EllipticAction

namespace Hopf.RibbonCompletion.EllipticDouble

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  (V : FDRep k U) (hV : 𝓡.category V) {M : Type*} [AddCommGroup M] [Module k M]
  (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M)
  {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}
  (hμ : FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
    𝓡.EllipticDouble.2.1 μ)

include hμ

/-- `∂_A` and `∂_B` are invertible and commute with the action of `U'`. -/
theorem isUnit_actOn_commute :
    IsUnit (actOn k V.V 𝓡.EllipticDouble α (matA 𝓡 V hV)) ∧
      IsUnit (actOn k V.V 𝓡.EllipticDouble α (matB 𝓡 V hV)) ∧ ∀ x,
        Commute (momentAction (α.comp μ) V x) (actOn k V.V 𝓡.EllipticDouble α (matA 𝓡 V hV)) ∧
          Commute (momentAction (α.comp μ) V x) (actOn k V.V 𝓡.EllipticDouble α (matB 𝓡 V hV)) :=
  ⟨((isFusionFamily_matA 𝓡).isUnit V hV).map _, ((isFusionFamily_matB 𝓡).isUnit V hV).map _,
    fun x => ⟨commute_coactAction_actOn (locallyFinitePart k U).2.1 𝓡.EllipticDouble.2.1 μ hμ.mul_eq
        α V (isConjugated_matA V hV) x,
      commute_coactAction_actOn (locallyFinitePart k U).2.1 𝓡.EllipticDouble.2.1 μ hμ.mul_eq
        α V (isConjugated_matB V hV) x⟩⟩

/-- **The braid group of the torus, closed or punctured, acts on the invariants**, `T_i` by the
braiding and the two translations of the last point by `∂_A`, `∂_B` on the last factor and `M`. -/
theorem exists_torusBraidGroup_action {hole : Prop}
    (hinv : ¬ hole → ∀ W Z hW hZ, ∀ z ∈ momentInvariants (α.comp μ) Z, ∀ w : W.V,
      𝓡.momentOperator α W Z hW hZ (w ⊗ₜ[k] z) = w ⊗ₜ[k] z) (n : ℕ) :
    let inv := momentInvariants (α.comp μ) (tensorPower V (n + 1))
    ∃ ρ : EllipticBraid.PuncturedTorusBraidGroup hole (n + 1) →* (inv ≃ₗ[k] inv), ∀ z : inv,
      (∀ i : Fin (n + 1 - 1),
        (ρ (EllipticBraid.exchange hole i) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          𝓡.braidOperator M V hV (n + 1) i z) ∧
        (ρ (EllipticBraid.horizontalLoop hole (Fin.last n)) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (matA 𝓡 V hV) z ∧
        (ρ (EllipticBraid.verticalLoop hole (Fin.last n)) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (matB 𝓡 V hV) z := by
  intro inv
  obtain ⟨T, A, B, hrel, hT, hA, hB⟩ :=
    exists_genRel_momentInvariants (isUnit_actOn_commute V hV α hμ).2.2 n
  obtain ⟨ρ, hρT, hρA, hρB⟩ := hrel.exists_torusBraidHom (hole := hole) fun h =>
    commutator_eq_pointLoop (hinv h) V hV n T A B hrel hT hA hB
  refine ⟨ρ, fun z => ⟨fun i => ?_, ?_, ?_⟩⟩
  · rw [hρT]; exact hT i z
  · rw [hρA]; exact hA z
  · rw [hρB]; exact hB z

/-- The braid group of the punctured torus acts on the invariants, for every quantum moment map. -/
theorem exists_braidGroup_action (n : ℕ) :
    let inv := momentInvariants (α.comp μ) (tensorPower V (n + 1))
    ∃ ρ : EllipticBraid.PuncturedTorusBraidGroup True (n + 1) →* (inv ≃ₗ[k] inv), ∀ z : inv,
      (∀ i : Fin (n + 1 - 1),
        (ρ (EllipticBraid.exchange True i) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          𝓡.braidOperator M V hV (n + 1) i z) ∧
        (ρ (EllipticBraid.horizontalLoop True (Fin.last n)) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (matA 𝓡 V hV) z ∧
        (ρ (EllipticBraid.verticalLoop True (Fin.last n)) z : (tensorPower V (n + 1)).V ⊗[k] M) =
          lastFactorOperator α V n (matB 𝓡 V hV) z :=
  exists_torusBraidGroup_action V hV α hμ (fun h => absurd trivial h) n

end Hopf.RibbonCompletion.EllipticDouble

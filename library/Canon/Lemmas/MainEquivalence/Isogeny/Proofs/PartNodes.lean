import Canon.Lemmas.MainEquivalence.Isogeny.LastNodes
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GluedLifts

/-!
# Nodes on the curve of a modification on discs

Let a chain on the curve map to one modification on discs to which all colours that act go.  We read
the nodes before and after it as nodes over the last part of the operation on the curve.

## Main result

* `MainEquivalence.nodeUnder_lastPart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke ModuleOperation

namespace MainEquivalence

/-- **The nodes on the curve of those of a modification on discs**: before it, after it and off its
labels. -/
theorem nodeUnder_lastPart {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GrpObj G] {A : GlobalChain.{u, u + 1} X G} {B : ColourChain.{u, u + 1} X G}
    (v : CrossChain A B) (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    (hb : v.operation.inputsBelow = actingInputs A.operation) {ρ σ : ModuleOperation.{u + 1}}
    (hA : A.operation = ρ) (hσ : σ = lastPart ρ) {t : A.operation ⟶ σ}
    (ht : t = eqToHom hA ≫ toLastPart ρ ≫ eqToHom hσ.symm) :
    (nodeUnder v (ChainPoint.startNode hB)).inputs = ∅ ∧
      nodeUnder v (ChainPoint.endNode hB) =
        ((GlobalCut.start (lastPart ρ)).1.lift (eqToHom hσ)).lift t ∧
      nodeUnder v (aroundAll (ChainPoint.endNode hB) Set.univ) =
        ((reachedNode ρ).lift (eqToHom hσ)).lift t := by
  have hM (M : GlobalNode (lastPart ρ)) := globalNode_cast hA (M.lift (toLastPart ρ))
    (inputs_lift_toLastPart ρ M)
  have hF := B.operation_eq
  have hτ : (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj B.operation)).isHecke = true := hF ▸ hB
  have hq (q : ChainNode B.chain.operation) (hq : q.inputs = FactorisationOperation.heckeInputs _) :
      (nodeUnder v q).inputs = actingInputs A.operation :=
    (inputs_crossLift hb _).trans ((congrArg _ ((node_cast hF q).2.1 hq)).trans
      (inputsOver_heckeInputs.trans hb))
  rw [lift_lastPart hA hσ ht, lift_lastPart hA hσ ht]
  refine ⟨?_, ?_, ?_⟩
  · refine (inputs_crossLift hb _).trans ((congrArg _ ((node_cast hF _).1 rfl)).trans ?_)
    exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h
  · exact GlobalNode.ext ((hq _ rfl).trans (hM _).1.symm) ((v.lift_punctured_eq_empty rfl).trans
      ((hM _).2.1 (punctured_lift_toLastPart ρ _)).symm)
  · refine GlobalNode.ext ((hq _ rfl).trans (hM _).1.symm) (Eq.trans ?_
      ((hM _).2.2 (punctured_lift_toLastPart ρ _)).symm)
    refine (congrArg _ ((node_cast hF _).2.2.2 rfl)).trans ((image_labelMap_univ hτ).trans ?_)
    rw [hb]

end MainEquivalence

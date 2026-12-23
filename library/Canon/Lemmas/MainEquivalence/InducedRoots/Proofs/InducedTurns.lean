import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairBundles

/-!
# Parts of induced chains

A morphism of groups and roots of a line bundle give a map from the chains of bundles for the first
group to those for the second one. It commutes with passing to parts of chains, and with the chain
of the first of two colours that act in turn.

## Main definitions and results

* `MainEquivalence.inducedTransport`: parts of induced chains.
* `MainEquivalence.nonempty_firstOfPair_inducedFibre`: the first of two colours.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace MainEquivalence

section Transports

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **Parts of induced chains** are induced. -/
def inducedTransport : (rootedCurveTransport L o).comp (inducedFibre i σ) ≅
    (inducedFibre i ρ).comp (rootedCurveTransport L₂ o) :=
  PointArrows.transportAlong (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L)
    (rootedCurveBase_exists_lift L₂) (rootedCurveBase_existsUnique_factor L₂) (inducedRoots i) rfl o

end Transports

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)

/-- **The chain of the first of two colours** that act in turn on an induced chain is induced. -/
theorem nonempty_firstOfPair_inducedFibre :
    Nonempty ((inducedFibre i (jointAction (pairJoin q hq) e)).comp (firstOfPair L₂ q hq e) ⟶
      (firstOfPair L q hq e).comp (inducedFibre i _)) := by
  let l := e ∘ q ∘ leftLabel n r
  have h := isPointEquivalence_forgetKept L₂ (r := r) l
  have : (rootedCurveTransport L₂ (forgetKept r l)).toFunctor.Full := ⟨(h.1 _ _).2⟩
  have : (rootedCurveTransport L₂ (forgetKept r l)).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ e => (h.1 _ _).1 e⟩
  have ⟨α⟩ := nonempty_hom_of_comp_fullyFaithful (F := rootedCurveTransport L₂ (forgetKept r l))
    (A := (inducedFibre i (jointAction (pairJoin q hq) e)).comp (firstAlone L₂ q hq e))
    (B := (firstAlone L q hq e).comp (inducedFibre i _))
    (BasedCategory.whiskerLeft (inducedFibre i _) (firstAloneHom L₂ q hq e) ≫
      (inducedTransport i (keptOfPair q hq e)).inv ≫ BasedCategory.whiskerRight
        (invTransformation (firstAloneHom L q hq e)) (inducedFibre i _) ≫
          BasedCategory.whiskerLeft (firstAlone L q hq e)
            (inducedTransport i (forgetKept r l)).hom)
  exact ⟨BasedCategory.whiskerRight α (rootedCurveTransport L₂ (toJoinAction _ _)) ≫
    BasedCategory.whiskerLeft (firstAlone L q hq e)
      (inducedTransport i (toJoinAction (keepFirst n r) l)).inv⟩

end MainEquivalence

end

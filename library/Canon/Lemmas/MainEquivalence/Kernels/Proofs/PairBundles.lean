import Canon.Lemmas.MainEquivalence.Isogeny.InducedActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor

/-!
# The bundles of chains by which two colours act in turn

A chain by which two Hecke colours act in turn has three bundles.  The first one is the first bundle
of the chain of the first colour and of that of the join, the last one the last bundle of the chain
of the second colour and of that of the join.  The chain of the first colour is compatible with maps
of groups.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_firstOfPair_first`,
  `SatakeTheory.MainEquivalence.nonempty_laterOfPair_last`: the outer bundles.
* `SatakeTheory.MainEquivalence.nonempty_firstOfPair_curveFibreMap`: maps of groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor SatakeTheory.Tori
open _root_.MainEquivalence (curveFibreMap curveTransportAlong)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {n r t s : ℕ}
  (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q) (e : Fin (t + 1) → Fin s)

/-- **The first bundle** is that of the chain of the first colour. -/
theorem nonempty_firstOfPair_first : Nonempty ((firstOfPair L q hq e).comp (labelsFirst L _) ⟶
    (joinOfPair L q hq e).comp (labelsFirst L e)) :=
  have ⟨α, _⟩ := exists_pairTransformation L
    (start_eq_lift (toJoinAction (keepFirst n r) (e ∘ q ∘ leftLabel n r)) fun _ => rfl)
    (start_eq_lift (forgetKept r (e ∘ q ∘ leftLabel n r)) fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have ⟨β, _⟩ := exists_pairTransformation L (start_eq_lift (keptOfPair q hq e) fun _ => rfl)
    (start_eq_lift (toJoinAction (pairJoin q hq) e) fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ⟨BasedCategory.whiskerLeft (firstAlone L q hq e) α ≫
    BasedCategory.whiskerRight (firstAloneHom L q hq e) (cutTupleAt L (GlobalCut.start _)) ≫ β⟩

omit [IsAlgClosed k] in
/-- **The last bundle** is that of the chain of the second colour. -/
theorem nonempty_laterOfPair_last : Nonempty ((laterOfPair L q hq e).comp (labelsLast L _) ⟶
    (joinOfPair L q hq e).comp (labelsLast L e)) :=
  have ⟨θ, _⟩ := exists_pairTransformation L (finish_eq_lift (secondOfPair q hq e) fun _ => rfl)
    (finish_eq_lift (toJoinAction (pairJoin q hq) e) fun _ => rfl) (fun _ => rfl) fun _ => rfl
  ⟨θ⟩

/-- **The chain of the first colour along a map of groups.** -/
theorem nonempty_firstOfPair_curveFibreMap {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) :
    Nonempty ((curveFibreMap i (jointAction (pairJoin q hq) e)).comp (firstOfPair L₂ q hq e) ⟶
      (firstOfPair L₁ q hq e).comp (curveFibreMap i _)) := by
  let l := e ∘ q ∘ leftLabel n r
  have h := isPointEquivalence_forgetKept L₂ (r := r) l
  have : (rootedCurveTransport L₂ (forgetKept r l)).toFunctor.Full := ⟨(h.1 _ _).2⟩
  have : (rootedCurveTransport L₂ (forgetKept r l)).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ e => (h.1 _ _).1 e⟩
  have ⟨α⟩ := nonempty_hom_of_comp_fullyFaithful (F := rootedCurveTransport L₂ (forgetKept r l))
    (A := (curveFibreMap i (jointAction (pairJoin q hq) e)).comp (firstAlone L₂ q hq e))
    (B := (firstAlone L₁ q hq e).comp (curveFibreMap i _))
    (BasedCategory.whiskerLeft (curveFibreMap i _) (firstAloneHom L₂ q hq e) ≫
      (curveTransportAlong i (keptOfPair q hq e)).inv ≫ BasedCategory.whiskerRight
        (invTransformation (firstAloneHom L₁ q hq e)) (curveFibreMap i _) ≫
          BasedCategory.whiskerLeft (firstAlone L₁ q hq e)
            (curveTransportAlong i (forgetKept r l)).hom)
  exact ⟨BasedCategory.whiskerRight α (rootedCurveTransport L₂ (toJoinAction _ _)) ≫
    BasedCategory.whiskerLeft (firstAlone L₁ q hq e)
      (curveTransportAlong i (toJoinAction (keepFirst n r) l)).inv⟩

end SatakeTheory.MainEquivalence

end

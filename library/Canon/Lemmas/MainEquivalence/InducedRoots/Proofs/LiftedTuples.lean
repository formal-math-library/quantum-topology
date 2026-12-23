import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.MainEquivalence.Isogeny.InducedActions
import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.MainEquivalence.Isogeny.MappedSquares
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence

/-!
# Chains with a lift of their last bundle

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  In the last part of a chain no colour acts.  So this part is a bundle with a root
and a tuple of points, and a lift of it to the first group is a lift of this bundle.

## Main definitions and results

* `MainEquivalence.liftedLast`: the last bundle of the first group.
* `MainEquivalence.exists_isPointEquivalence_liftedLast`: such chains are a fibre product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory SatakeTheory.ModuleFibre
  SatakeTheory.Tori SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) (ρ : ModuleOperation.{u + 1})

/-- The last bundle of the first group, with its root and the tuple of points. -/
abbrev liftedLast : (curveLifts i (toLastPart ρ)).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L₁).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  (fiberProductSnd _ _).comp (startFunctor L₁ (lastPart ρ))

/-- The start of the last part is the end of the whole. -/
theorem start_lift_toLastPart :
    (GlobalCut.start (lastPart ρ)).lift (toLastPart ρ) = finish ρ :=
  Subtype.ext (GlobalNode.ext (inputs_lift_toLastPart ρ _) (Set.image_empty _))

/-- The last part of a chain is a bundle with a root and a tuple of points. -/
theorem isPointEquivalence_startFunctor_lastPart {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (L : StackLine (bunStack X G)) : IsPointEquivalence (startFunctor L (lastPart ρ)) :=
  have h : IsIdle (lastPart ρ) := inputs_lastPart ρ (finish (lastPart ρ)).1
  have := h.faithful_startFunctor (L := L)
  have := h.full_startFunctor (L := L)
  .of_full_faithful (reachesPoints_startFunctor L (lastPart ρ))

/-- **Chains with a lift of their last bundle are a fibre product** over bundles with a root and a
tuple of points. -/
theorem exists_isPointEquivalence_liftedLast :
    ∃ θ : (fiberProductFst _ _).comp (cutTuple L₂ (finish ρ)) ⟶
        (liftedLast i ρ).comp (inducedTuples i _),
      IsPointEquivalence (pairLift (fiberProductFst (rootedCurveTransport L₂ (toLastPart ρ))
        (curveFibreMap i (lastPart ρ))) (liftedLast i ρ) θ) := by
  let α : (rootedCurveTransport L₂ (toLastPart ρ)).comp (startFunctor L₂ (lastPart ρ)) ⟶
      (BasedFunctor.id _).comp (cutTuple L₂ (finish ρ)) :=
    invTransformation (eqToHom (congrArg (cutTuple L₂) (start_lift_toLastPart ρ).symm) ≫
      cutTupleTransport L₂ (toLastPart ρ) (GlobalCut.start _))
  exact ⟨_, isPointEquivalence_mapFiberProduct (α := α)
    (β := invTransformation (inducedCut i (GlobalCut.start (lastPart ρ))))
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
    (isPointEquivalence_startFunctor_lastPart ρ L₁) (isPointEquivalence_startFunctor_lastPart ρ L₂)⟩

end MainEquivalence

end

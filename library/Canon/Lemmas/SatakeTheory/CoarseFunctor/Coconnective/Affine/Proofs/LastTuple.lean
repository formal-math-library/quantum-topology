import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Pullback from the last bundle of a chain

The map from the chains of an operation to their last bundle with its root and the tuple of points
is universally left adjointable for a connected reductive group: up to a transport to the chains of
an identity it is an equivalence on points.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_endTuple`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Universal left adjointability passes along transformations** of morphisms. -/
theorem isUniversallyLeftAdjointable_of_natTrans {k : Type u} [Field k] [CharZero k]
    {W V : ClassicalPrestack k} {F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : G ⟶ F)
    (H : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap G) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let β := invTransformation α
  have (a : W.obj) : IsIso (β.toNatTrans.app a) := isIso_transformation_app β a
  exact isUniversallyLeftAdjointable_deRhamMap_congr (NatIso.ofComponents
    (fun a => @asIso _ _ _ _ (β.toNatTrans.app a) (this a)) fun f => β.toNatTrans.naturality f)
    (fun a => map_basedNatTrans_app β a) H

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}

include hH in
/-- **The last bundle of chains with its root and the tuple of points** is universally left
adjointable. -/
theorem isUniversallyLeftAdjointable_endTuple :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (endTuple L h)) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  obtain ⟨hdesc, hadj⟩ := descended_and_adjointable_toEnd (X := X) hH (h := h)
  let E : (rootedCurveFibre L (identityOperation Z)).toBasedCategory ⥤ᵇ
      (rootedTuples L Z.size).toBasedCategory := cutTuple L (GlobalCut.start (identityOperation Z))
  refine isUniversallyLeftAdjointable_of_natTrans (F := (rootedCurveTransport L (toEnd h)).comp E)
    (eqToHom (congrArg (cutTuple L) (start_lift_toEnd h).symm) ≫
      cutTupleTransport L (toEnd h) (GlobalCut.start (identityOperation Z))) ?_
  rw [deRhamMap_comp]
  exact Prestack.IsUniversallyLeftAdjointable.comp
    (fun A t => (isUniversallyLeftAdjointable_rootedCurveTransport
      (GlobalCut.start (identityOperation Z)) (toEnd h) hdesc hadj).isLeftAdjointableAt_field _)
    (isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      (isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
        isEquivalence_fibre_startFunctor (isIdle_identityOperation Z) L R))

end SatakeTheory.CoarseFunctor

end

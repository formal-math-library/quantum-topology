import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExteriorValues

/-!
# Exterior products and functors with labels

Half-twisted crystals on bundles have exterior products with crystals on the tuples of points.  A
functor with labels takes them to exterior products on local systems.  Colours act on them through
their values at half-twisted crystals without labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.areNaturallyEquivalent_exterior`
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_exterior_action`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))} (hc : IsLabelledFunctor hS hG c c₁)
  (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj} (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {T} (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T)
  {E : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hE : E ≫ (halfTwistedProd L _).ι =
    lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
      (snd _ _ ≫ halfTwistedFst L _ ≫ (halfTwistedProd L _).ι) ≫ T)

include hc hI hU hL hA hT hE

/-- **Functors with labels keep exterior products** with crystals on the tuples of points. -/
theorem IsLabelledFunctor.areNaturallyEquivalent_exterior {T'} (hT' : (qcohMonoidal hq
      (localSystemsWithTuples X BG (Labels.{u} m))).IsTensorProduct T') :
    AreNaturallyEquivalent (E ≫ c₁) (lift
      (fst (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _ ≫
        underlyingPullback (prod.snd (localSystems X BG) _))
      (snd _ _ ≫ c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m))) ≫ T') := by
  have hN := (carries_halfTwistedFst (L := L) hG hA (m := 0) (n := m + 1)
    (relabelModule _ Fin.elim0)).precomp
      (snd (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) (halfTwisted L : SSet.{u + 1}))
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  refine (hc.action_comp hT' (isAction_exteriorCrystals hS hI hU hG hL hA
    ((congrArg (Carries _ _ _) (Category.assoc _ _ _).symm).mp hN) hT
      (hE.trans (congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _).symm)))).trans
      ((Operators.areNaturallyEquivalent_lift ?_ ?_).comp_right T')
  · rw [Category.assoc, ← Prestack.underlyingPullback_comp, Tori.restrictToTuple_comp_spreadProj]
    exact areNaturallyEquivalent_refl _
  · exact (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
      (hc.halfTwistedFst_comp.comp_left _)

omit hc in
include hS in
/-- **Colours act on exterior products** with crystals on the tuples through their values. -/
theorem areNaturallyEquivalent_exterior_action
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (ha : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (crystalsToFibre hG (m + 1)) (a ≫ crystalsToFibre hG (m + 1)))
    {b : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (b ≫ crystalsToFibre hG (m + 1)))
    {E' : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hE' : E' ≫ (halfTwistedProd L _).ι =
      lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (snd _ _ ≫ b ≫ (halfTwistedProd L _).ι) ≫ T) :
    AreNaturallyEquivalent (E ≫ a) E' := by
  refine areNaturallyEquivalent_comp_exterior hS hG hL hA hI hU (φ := id) (ψ := id) (a := a)
    (b := b) (y := snd _ _) (V := fst _ _) ?_ hb hT hT
      (hE.trans (congrArg (fun w => lift _ w ≫ T) (Category.assoc _ _ _).symm))
      (hE'.trans (congrArg₂ (fun v w => lift v w ≫ T) ?_ ?_))
  · exact (congrArg (IsAction χ hχ id _ · _) ((congrArg (· ≫ crystalsToFibre hG (m + 1))
      (labelPullback_id L (m + 1))).trans (Category.id_comp _))).mpr ha
  · have e : underlyingPullback (tuplesDiagonal X fun i : Labels.{u} m =>
        (ULift.up (id i.down) : Labels.{u} m)) = 𝟙 _ :=
      (congrArg _ (tuplesDiagonal_id X)).trans (Prestack.underlyingPullback_id _)
    rw [e, Category.comp_id]
  · have e := congrArg ((snd (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})
      (halfTwisted L : SSet.{u + 1}) ≫ b) ≫ ·) (labelPullback_id L (m + 1))
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (halfTwistedProd L _).ι) (e.trans (Category.comp_id _)).symm)

end SatakeTheory.CoarseFunctor

end

import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.ModuleMaps
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CarriedColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FamilyPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SatakeFibre

/-!
# Change of labels on the automorphic side

Half-twisted crystals on bundles with a tuple of points are the fibre of the automorphic family over
the module with as many labels.  Transport along a map of labels is pullback of crystals along the
map of tuples, so it preserves small colimits.

## Main results

* `SatakeTheory.ModuleFibre.carries_crystalsToFibre`: transport is pullback.
* `SatakeTheory.ModuleFibre.preservesSmallColimits_of_carries_satakeFamily`: colimits, for the family
  with the sources of a Satake map as colours.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair

namespace SatakeTheory.ModuleFibre

/-- No colour acts along a map from a tuple without colours. -/
theorem isIdle_mapOperation {n : ℕ} {Z : HeckeActionOperad.{u + 1}}
    (f : HeckeActionOperad.moduleObject n ⟶ Z) : IsIdle (mapOperation f) :=
  Set.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i

section Pullback

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {n m : ℕ}

/-- The pullback of half-twisted crystals along a map of labels. -/
def labelPullback (L : StackLine (bunStack X (hopfGroup k H))) (φ : Fin n → Fin m) :
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) :=
  LocalHecke.negatedPullback (relabel L fun i : ULift.{u} (Fin n) => ULift.up (φ i.down))
    (γ := prodNegCentre L _) (δ := prodNegCentre L _)
    fun _ => ClassicalPrestack.FiberProductPoint.Hom.ext rfl
      ((pointsStackMap X fun i : ULift.{u} (Fin n) => ULift.up (φ i.down)).map_id _)

/-- Among all crystals it is the pullback. -/
theorem labelPullback_ι (L : StackLine (bunStack X (hopfGroup k H))) (φ : Fin n → Fin m) :
    labelPullback L φ ≫ (halfTwistedProd L _).ι = (halfTwistedProd L _).ι ≫
      ClassicalPrestack.dmodPullback
        (relabel L fun i : ULift.{u} (Fin n) => ULift.up (φ i.down)) :=
  negatedPullback_ι _ _

end Pullback

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n m : ℕ}

/-- The value at the module of the sections given by crystals. -/
def tupleValue {K : SSet.{u + 1}}
    (M : K ⟶ (Prestack.QCoh (rootedTuples L n).deRham : SSet.{u + 1})) :
    PositionValue (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
      (p := moduleFamilyProj k) (M ≫ tupleSections hG n) (tuplePosition.{u} n) where
  space := Prestack.dgPoints (rootedTuples L n).deRham
  base := Prestack.dgPoints.algebra _
  map := operationMap hG (startFunctor L (identityOperation (HeckeActionOperad.moduleObject n)))
  map_base := operationMap_algebra hG _
  sections := M
  valueAt_eq := (Category.assoc _ _ _).trans (congrArg (M ≫ ·) (tupleSections_moduleValue hG n))

/-- **Transport along a map of labels is pullback of crystals** along the map of tuples. -/
theorem carries_crystalsToFibre (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (f : HeckeActionOperad.moduleObject.{u + 1} n ⟶ HeckeActionOperad.moduleObject m)
    {K : SSet.{u + 1}} {M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) :
      SSet.{u + 1})}
    {N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) : SSet.{u + 1})}
    (e : AreNaturallyEquivalent (M ≫ (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback
      (relabel L fun i : ULift.{u} (Fin n) => ULift.up (f.label i.down)))
      (N ≫ (halfTwistedProd L _).ι)) :
    Carries (globalAutomorphicFamily.proj χ hχ) f (M ≫ crystalsToFibre hG n)
      (N ≫ crystalsToFibre hG m) := by
  have hf := isIdle_mapOperation f
  have hE := isEquivalence_fibre_startFunctor hf L
  have hin := isTransportedMap_toStart hG (f := f) (cutTupleTransport L (toStart f)
    (GlobalCut.start (identityOperation (HeckeActionOperad.moduleObject.{u + 1} n))))
  have hout := isTransportedMap_toEnd hG (f := f) (cutTupleTransport L (toEnd f)
    (GlobalCut.start (identityOperation (HeckeActionOperad.moduleObject.{u + 1} m))))
  rw [cutTuple_lift L hf, operationMap_comp] at hin
  rw [cutTuple_lift L hf] at hout
  have hr {r : ℕ} {Q : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin r))) : SSet.{u + 1})} :
      (Q ≫ crystalsToFibre hG r) ≫ (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple r)).ι ≫
        (globalAutomorphicFamily χ hχ).ι = ((Q ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG r) ≫
          LanglandsSpectral.toFamily _ _ _ (moduleTuple r) := by
    rw [Category.assoc, crystalsToFibre_ι]
    simp only [Category.assoc]
  exact carries_of_pullback (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (leftFibrations_globalOperations χ hχ hG) (P := automorphicObjects χ hχ) rfl hA
    (c := tuplePosition.{u} m) (fun i => (eq_tuplePosition i).symm) (i := tuplePosition.{u} n)
    (fun i => ⟨fun _ => (eq_tuplePosition i).symm, fun e => by
      subst e
      exact ModuleOperation.positionsMap_modulePosition f⟩)
    (a' := (M ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG n) hr (tupleValue hG _)
    (b' := (N ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG m) hr (tupleValue hG _)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (HeckeActionOperad.moduleObject.{u + 1} m)) L R)
    (J := operationMap hG (startFunctor L (mapOperation f))) (operationMap_algebra hG _)
    (descends_operationMap hG _ fun R _ => hE R) (g := relabelPoints L f.label)
    (relabelPoints_algebra L _) hin hout
    (comp_dmodPullback_ι _ M _) e

include hG in
/-- **Transport along a map of labels preserves small colimits.** -/
theorem preservesSmallColimits_of_carries
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {f : HeckeActionOperad.moduleObject.{u + 1} n ⟶ HeckeActionOperad.moduleObject m}
    {K : SSet.{u + 1}} {a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm _) :
      SSet.{u + 1})} {b : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) _ : SSet.{u + 1})}
    (h : Carries (globalAutomorphicFamily.proj χ hχ) f a b)
    (ha : SSet.PreservesSmallColimits.{u} a) : SSet.PreservesSmallColimits.{u} b := by
  refine h.preservesSmallColimits hA (isEquivalence_crystalsToFibre hG n)
    (isEquivalence_crystalsToFibre hG m) (P := labelPullback L f.label)
    (preservesSmallColimits_negatedPullback _ (prodNegCentre_mul_self L _) _) ?_ ha
  exact (congrArg (Carries _ f · _) (Category.id_comp _)).mp (carries_crystalsToFibre hG hA f
    (M := 𝟙 _) (N := labelPullback L f.label) ((congrArg₂ AreNaturallyEquivalent
      (Category.id_comp _) (labelPullback_ι L f.label)).mpr (areNaturallyEquivalent_refl _)))

include hG in
/-- **In the family with the sources of a Satake map as colours transport along a map of labels
preserves small colimits.** -/
theorem preservesSmallColimits_of_carries_satakeFamily {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {f : HeckeActionOperad.moduleObject.{u + 1} n ⟶ HeckeActionOperad.moduleObject m}
    {K : SSet.{u + 1}} [Quasicategory K]
    {a : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm _) : SSet.{u + 1})}
    {b : K ⟶ (fibre (satakeFamily.proj hχ S) _ : SSet.{u + 1})}
    (h : Carries (satakeFamily.proj hχ S) f a b) (ha : SSet.PreservesSmallColimits.{u} a) :
    SSet.PreservesSmallColimits.{u} b := by
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hp.1
  have := hA.1
  have hi (Y : HeckeActionOperad.{u + 1}) (hY : (FactorisationOperad.toFinPtd.obj
      (HeckeActionOperad.algebraPart.obj Y)).card = 0) : IsEquivalence (forgetSource hχ S Y) := by
    have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose hY
    have := quasicategory_fibre (satakeFamily.proj hχ S) (nerveEquiv.symm Y)
    have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y)
    exact isEquivalence_of_isIso (forgetSource hχ S Y)
  have hn := hi (HeckeActionOperad.moduleObject n) rfl
  have hm := hi (HeckeActionOperad.moduleObject m) rfl
  have := hn.1
  have := hn.2.1
  have := hm.1
  have := hm.2.1
  exact preservesSmallColimits_of_comp_isEquivalence hm (preservesSmallColimits_of_carries hG hA
    (h.map rfl (isCoCartesianEdge_fst_satakeFamily hS hG hL hA))
      (PresentableObj.preservesSmallColimits_comp ha hn.preservesSmallColimits))

end SatakeTheory.ModuleFibre
end

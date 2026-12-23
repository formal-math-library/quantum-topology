import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ColouredCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.UntwistProduct

/-!
# Sections at the colours and at the module as a pair

An object of the automorphic family over some colours beside the module, whose sections at the
module are a half-twisted crystal, has this crystal as its module part.

## Main results

* `SatakeTheory.ModuleFibre.carries_forgetColours`: the module part.
* `SatakeTheory.ModuleFibre.exists_isColoured_crystals`: the object with given sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {K : SSet.{u + 1}} {P : FactorisationOperad.{u + 1}} {s : ℕ}
  {M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (withModule P s))}
  (hM : a ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition (withModule P s)) =
    M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (withModule P s))
  {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) :
    SSet.{u + 1})}
  (hg : g ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι = a ≫ toFamily _ _ _ _)

/-- The value at the module of sections given there by crystals. -/
def besideValue : PositionValue (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (p := moduleFamilyProj k) a (ModuleOperation.modulePosition (withModule P s)) where
  space := Prestack.dgPoints (rootedTuples L s).deRham
  base := Prestack.dgPoints.algebra _
  map := operationMap hG (startFunctor L (identityOperation (withModule P s)))
  map_base := operationMap_algebra hG _
  sections := M ≫ (halfTwistedProd L _).ι
  valueAt_eq := hM.trans (Category.assoc _ _ _).symm

include hA hM hg in
/-- **The module part of sections given at the module by a crystal** is the crystal. -/
theorem carries_forgetColours :
    Carries (globalAutomorphicFamily.proj χ hχ) (forgetColours P s) g
      (M ≫ crystalsToFibre hG s) := by
  have hf : IsIdle (mapOperation (forgetColours P s)) :=
    Set.eq_empty_of_forall_notMem fun i hi => Bool.false_ne_true hi.1
  have hE := isEquivalence_fibre_startFunctor hf L
  have hin := isTransportedMap_toStart hG (f := forgetColours P s) (cutTupleTransport L (toStart _)
    (GlobalCut.start (identityOperation (withModule P s))))
  have hout := isTransportedMap_toEnd hG (f := forgetColours P s) (cutTupleTransport L (toEnd _)
    (GlobalCut.start (identityOperation (HeckeActionOperad.moduleObject.{u + 1} s))))
  rw [cutTuple_lift L hf, operationMap_comp] at hin
  rw [cutTuple_lift L hf] at hout
  have hr : (M ≫ crystalsToFibre hG s) ≫ (fibre (globalAutomorphicFamily.proj χ hχ)
      (moduleTuple s)).ι ≫ (globalAutomorphicFamily χ hχ).ι =
        ((M ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG s) ≫
          LanglandsSpectral.toFamily _ _ _ (moduleTuple s) := by
    rw [Category.assoc, crystalsToFibre_ι]
    simp only [Category.assoc]
  refine carries_of_pullback (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (leftFibrations_globalOperations χ hχ hG) (P := automorphicObjects χ hχ) rfl hA
    (c := tuplePosition.{u} s) (fun i => (eq_tuplePosition i).symm)
    (i := ModuleOperation.modulePosition (withModule P s))
    (fun i => positionsMap_forgetting_iff _ rfl (fun _ => rfl) i _)
    (a' := a) hg (besideValue hG hM)
    (b' := (M ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG s) hr (tupleValue hG _)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (HeckeActionOperad.moduleObject.{u + 1} s)) L R)
    (J := operationMap hG (startFunctor L (mapOperation (forgetColours P s))))
    (operationMap_algebra hG _)
    (descends_operationMap hG _ fun R _ => hE R) (g := relabelPoints L id)
    (relabelPoints_algebra L _) hin hout
    (comp_dmodPullback_ι (relabel L id) M _) ?_
  have h : relabel L (id : ULift.{u} (Fin s) → _) = BasedFunctor.id _ :=
    (DerivedFoundations.existsUnique_prodLift (ClassicalPrestack.fiberProductFst _ _)
      (ClassicalPrestack.fiberProductSnd _ _)).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have e : M ≫ (halfTwistedProd L _).ι ≫ ClassicalPrestack.dmodPullback (relabel L id) =
      M ≫ (halfTwistedProd L _).ι :=
    congrArg (M ≫ ·) ((congrArg (_ ≫ ·) ((congrArg ClassicalPrestack.dmodPullback h).trans
      (Tori.dmodPullback_id _))).trans (Category.comp_id _))
  have := Prestack.quasicategory_qcoh (rootedTuples L s).deRham
  exact (congrArg (AreNaturallyEquivalent · _) e).mpr (areNaturallyEquivalent_refl _)

omit hA hM hg in
include hA in
/-- **Half-twisted colours and half-twisted crystals at the module** are the colours and the module
part of an object whose sections at both they are. -/
theorem exists_isColoured_crystals
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (C : K ⟶ sectionsInto (LocalHecke.halfTwistedObjects k H X) (ComposableArrows.mk₀ P))
    (M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})) :
    ∃ (a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (withModule P s)))
      (g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) :
        SSet.{u + 1})),
      a ≫ colourRestriction χ hχ (withModule P s) = C ≫ (sectionsInto _ _).ι ∧
        a ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition (withModule P s)) =
          M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (withModule P s) ∧
        g ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι = a ≫ toFamily _ _ _ _ ∧
        IsColoured χ hχ (C ≫ toFullFibre _ _) (M ≫ crystalsToFibre hG s) g := by
  obtain ⟨a, g, hC, hM, hg, hc⟩ := exists_colouredCrystals (χ := χ) (hχ := hχ) hG C M
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P)
  exact ⟨a, g, hC, hM, hg, (congrArg (AreNaturallyEquivalent · _) hc).mpr
    (areNaturallyEquivalent_refl _), carries_forgetColours hG hA hM hg⟩

end SatakeTheory.ModuleFibre

end

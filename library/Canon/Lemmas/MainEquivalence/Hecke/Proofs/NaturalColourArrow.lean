import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow

/-!
# The D-modules of Hecke colours

The universal arrow of an action of Hecke colours on half-twisted crystals is natural in the colour:
its source is the product of the crystal with the D-module of the colour on the chains of the
action, which is a functor of the colour that preserves small colimits.

## Main results

* `SatakeTheory.MainEquivalence.exists_naturalArrow_of_colours`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.ModuleFibre SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- Families of sections over a colour have D-modules that preserve small colimits when their values
do. -/
theorem preservesSmallColimits_chainSheaves {K : SSet.{u + 1}} [Quasicategory K]
    {C : K ⟶ (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) : SSet.{u + 1})}
    (hC : SSet.PreservesSmallColimits.{u} ((C ≫ (sectionsInto _ _).ι) ≫
      LocalHecke.colourValue k H X (Y := (heckeObject.{u + 1} n).points) (0 : Fin 1))) :
    SSet.PreservesSmallColimits.{u} (C ≫ chainSheaves hG e) := by
  have := isIso_ofLabelsSheaf hG n s
  have := quasicategory_moduleBase k
  have := MarkedPair.quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (Sections.positionBase (LanglandsTheory.Hecke.localOperations k H X)
      (LocalHecke.localAlgebras k H X) (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points)
        (0 : Fin 1))
  have : Quasicategory (underlying (coCartesianSectionsProj (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (labelsFibre hG n s).deRham ▷ NFin.{u + 1})) : SSet.{u + 1}) :=
    Prestack.quasicategory_qcoh _
  have h := PresentableObj.preservesSmallColimits_comp hC
    (isEquivalence_of_isIso (asIso (ofLabelsSheaf hG n s)).inv).preservesSmallColimits
  have h' := PresentableObj.preservesSmallColimits_comp h
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (labelsChainColour hG e)))
  exact h'

/-- Values at one colour of functors that are inverse to sections over it. -/
theorem nonempty_chainSheaves_iso
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {C : heckeColours k H X n ⟶ (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) : SSet.{u + 1})}
    (hC : AreNaturallyEquivalent (C ≫ toFullFibre _ _) (𝟙 _))
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀) {c₀ : (heckeColours k H X n) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) :
    Nonempty (hoObj ((C ≫ chainSheaves hG e).app _ c₀) ≅ hoObj (labelsChainSheaf hG e hv₀)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  obtain ⟨C₁, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (LanglandsTheory.Hecke.localOperations k H X)
      (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hE : IsEquivalence (toFullFibre (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points)) :=
    isEquivalence_toFullFibre isClosedUnderEquivalences_isHalfTwisted _ hp
  have := hE.1
  have := Prestack.quasicategory_qcoh (labelsActionFibre L e).deRham
  have h : AreNaturallyEquivalent (toFullFibre (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) ≫ C) (𝟙 _) :=
    hE.cancel_right ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)).mp (hC.comp_left (toFullFibre _ _)))
  obtain ⟨i⟩ := (h.comp_right (chainSheaves hG e)).nonempty_iso_hoFunctor
  have h₀ : (chainSheaves hG e).app _ C₁ = labelsChainSheaf hG e hv₀ :=
    congrArg ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv₀ hc₀)
  exact ⟨i.app (hoObj C₁) ≪≫ eqToIso (congrArg hoObj h₀)⟩

/-- **The universal arrow of an action is natural in the colour**, too. -/
theorem exists_naturalArrow_of_colours
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c))))) :
    ∃ κ : heckeColours k H X n ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} κ ∧
      (∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (colourChain.{u} n) v₀) {c₀ : (heckeColours k H X n) _⦋0⦌}, c₀.1.1 = ⟨_, v₀, hv₀⟩ →
        Nonempty (hoObj (κ.app _ c₀) ≅ hoObj (labelsChainSheaf hG e hv₀))) ∧
      ∀ {D : SSet.{u + 1}} [Quasicategory D] {c : D ⟶ heckeColours k H X n}
        {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))},
        IsAction χ hχ e c (M ≫ crystalsToFibre hG s) (N ≫ crystalsToFibre hG s) →
        ∃ η : ((hoFunctor.map M).toFunctor ⋙ tupleColours L s ⋙
              colourPullback (deRhamMap (labelsFirst L e))) ⊗
                ((hoFunctor.map (c ≫ κ)).toFunctor ⋙ toSheafColours _) ⟶
            (hoFunctor.map N).toFunctor ⋙ tupleColours L s ⋙
              colourPullback (deRhamMap (labelsLast L e)),
          ∀ F, (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo (η.app F) := by
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have hQ : Quasicategory (heckeColours k H X n) :=
    quasicategory_fibre (automorphicFamily.proj k H X) _
  obtain ⟨C, hC, hc⟩ := LocalHecke.exists_colourValue hL (Y := (heckeObject.{u + 1} n).points)
    (r := (0 : Fin 1)) (Subsingleton.elim (α := Fin 1) 0) rfl
    (PresentableObj.preservesSmallColimits_id (heckeColours k H X n))
  refine ⟨C ≫ chainSheaves hG e, preservesSmallColimits_chainSheaves hG e hc, fun hv₀ _ hc₀ =>
    nonempty_chainSheaves_iso hG e hL hC hv₀ hc₀, fun {D} _ {c M N} h => ?_⟩
  have := (isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s).2.1
  have hc' : AreNaturallyEquivalent (Y := heckeColours k H X n) ((c ≫ C) ≫ toFullFibre _ _) c :=
    hC.comp_left c
  exact exists_naturalArrow_of_sections hG hL hA hU (C := c ≫ C) (h.of_areNaturallyEquivalent hA hR
    hc'.symm (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _))

end SatakeTheory.MainEquivalence

end

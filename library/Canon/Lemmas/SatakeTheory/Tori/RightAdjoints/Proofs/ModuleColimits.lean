import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.SourceColours
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeColimits

/-!
# Acting with one colour preserves small colimits in the module

One half-twisted sheaf over a Hecke colour acts on a family of modules that preserves small colimits
with values that preserve small colimits.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ModuleFibre.preservesSmallColimits_of_constantColour`,
  `SatakeTheory.ModuleFibre.preservesSmallColimits_of_constantSource`: colours of the automorphic
  family and sources of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke InfinityCat.MarkedPair

open LanglandsSpectral hiding localOperations localAlgebras

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Half-twisted sheaves over a tuple are given by sections. -/
theorem exists_const_toFullFibre
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {P : FactorisationOperad.{u + 1}}
    (x : (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ P) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}) :
    ∃ x' : (sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ P) : SSet.{u + 1}) _⦋0⦌,
      AreNaturallyEquivalent (SSet.const x' ≫ toFullFibre _ _) (SSet.const x : K ⟶ _) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  obtain ⟨-, -, R, -, hR⟩ := isEquivalence_toFullFibre
    (isClosedUnderEquivalences_isHalfTwisted (k := k) (H := H) (X := X)) (ComposableArrows.mk₀ P) hp
  exact ⟨R.app _ x, (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (const_comp _ _))) (Category.comp_id _)).mp (hR.comp_left (SSet.const x))⟩

end SatakeTheory.LocalHecke

open SatakeTheory.LocalHecke (localAlgebras halfTwistedObjects exists_const_toFullFibre)

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {P : FactorisationOperad.{u + 1}} {s t : ℕ} {K : SSet.{u + 1}}

/-- **Acting with one colour on modules preserves small colimits.** -/
theorem preservesSmallColimits_of_constantColour
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {f : withModule P s ⟶ HeckeActionOperad.moduleObject t}
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation
          (ComposableArrows.mk₁ f)).map (pushHom (tuplePosition.{u} t))))))
    {x : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet.{u + 1}) _⦋0⦌}
    {c : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1})}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) : SSet)}
    (hg : IsColoured χ hχ (SSet.const x) c g)
    {b : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm _) : SSet.{u + 1})}
    (hb : Carries (globalAutomorphicFamily.proj χ hχ) f g b) :
    SSet.PreservesSmallColimits.{u} b := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P)
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (withModule P s))
  have := quasicategory_moduleBase k
  -- the colour
  obtain ⟨x', hx'⟩ := exists_const_toFullFibre hL x K
  -- the module
  obtain ⟨hN, hM, G, hG₁, hG₂⟩ := isEquivalence_crystalsToFibre hG s
  have hGe : IsEquivalence G := ⟨hM, hN, _, hG₂.symm, hG₁.symm⟩
  obtain ⟨a, g', haC, haM, hg', h⟩ := exists_isColoured_crystals (s := s) hG hA hL
    (SSet.const x' : K ⟶ _) (c ≫ G)
  have hcG : AreNaturallyEquivalent ((c ≫ G) ≫ crystalsToFibre hG s) c :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (Category.comp_id _)).mp
      (hG₂.comp_left c)
  have hgg := hg.unique hG hL hA ⟨h.1.trans hx', h.2.of_target hcG⟩
  refine preservesSmallColimits_of_carries_of_constant
    (leftFibrations_globalOperations χ hχ hG) hA
    (Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG)
    (isClosedUnderEquivalences_globalAutomorphic χ hχ) eq_tuplePosition
    (hasOutputPush_of_transport _ _ (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
      hU) (i := ModuleOperation.modulePosition (withModule P s)) ?_ hg' ?_
    (fun i hi _ => ?_) (hb.of_source hgg.symm)
  · exact (ModuleOperation.positionsMap_modulePosition f).trans (congrArg some (eq_tuplePosition _))
  · rw [haM]
    have := Prestack.quasicategory_qcoh (rootedTuples L s).deRham
    have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
      (Sections.positionBase (globalOperations χ hχ) (globalAlgebras χ hχ)
        (ComposableArrows.mk₀ (withModule P s)) (ModuleOperation.modulePosition (withModule P s)))
    exact PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp hc hGe.preservesSmallColimits)
      (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_negatedSheaves_ι (prodNegCentre L _) (prodNegCentre_mul_self L _))
        (isEquivalence_moduleSections hG _).preservesSmallColimits)
  · obtain ⟨r', rfl⟩ := exists_keptPosition_eq i hi
    have hi : IsIso (keptPositionPoints HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (withModule P s)) r') :=
      isIso_keptPointsAt_keptColourDgPoints χ hχ _
    have e := keepSections_valueAt HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
      (ComposableArrows.mk₀ (withModule P s)) r'
    obtain ⟨-, -, R, hR, -⟩ := (descends_iff_isEquivalence (keptPositionPoints_base _ _ _
      (pullback.lift_snd _ _ _) _ _)).1 (descends_of_isIso (innerFibration_moduleFamilyProj k)
        (keptPositionPoints HeckeActionOperad.algebraEmbedding
          (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
            (ComposableArrows.mk₀ (withModule P s)) r'))
    have h₁ := (congrArg (a ≫ ·) e).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) haC).trans ((Category.assoc _ _ _).trans (const_comp _ _))))
    have h₂ := hR.comp_left (a ≫ valueAt _ _ _ _
      (keptPosition HeckeActionOperad.algebraEmbedding (ComposableArrows.mk₀ (withModule P s)) r'))
    have h₃ := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R) ((Category.assoc _ _ _).trans h₁)).trans (const_comp _ R))
    exact ⟨_, (congrArg₂ AreNaturallyEquivalent (Category.comp_id _) h₃).mp h₂⟩

/-- **Acting with one source of a Satake functor on modules preserves small colimits.** -/
theorem preservesSmallColimits_of_constantSource [Quasicategory K] {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {f : withModule P s ⟶ HeckeActionOperad.moduleObject t}
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation
          (ComposableArrows.mk₁ f)).map (pushHom (tuplePosition.{u} t))))))
    {v : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1}) _⦋0⦌}
    {c : K ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1})}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {g : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (withModule P s)) : SSet.{u + 1})}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours P s) (SSet.const v) c g)
    {b : K ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject t)) : SSet.{u + 1})}
    (hb : Carries (satakeFamily.proj hχ S) f g b) : SSet.PreservesSmallColimits.{u} b := by
  have := (isCoCartesianFibration_satakeFamily hχ hS hG hL hA).1
  have (n : ℕ) := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject n) rfl
  have (n : ℕ) := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject n))
  have he (n : ℕ) := isEquivalence_of_isIso (forgetSource hχ S (HeckeActionOperad.moduleObject n))
  have := (he s).2.1
  have := (he t).2.1
  have hc' := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have h := hg.1.comp_right (fibreMap S hS.choose _)
  rw [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc, const_comp] at h
  exact preservesSmallColimits_of_comp_isEquivalence (he t)
    (preservesSmallColimits_of_constantColour hL hG hA hU
      (PresentableObj.preservesSmallColimits_comp hc (he s).preservesSmallColimits)
        ⟨h, hg.2.map rfl hc'⟩ (hb.map rfl hc'))

end SatakeTheory.ModuleFibre

end

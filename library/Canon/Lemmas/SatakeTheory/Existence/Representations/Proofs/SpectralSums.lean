import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationEquivalence
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationSheaves
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FunctorOnMaps
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.RepresentationPoints
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.RestrictedSheaves
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# The one-label functor of representations keeps finite sums

The sheaves on a classifying stack that representations give keep finite sums, since the derived
category of representations maps to them and keeps small sums.  Restriction to the points over one
label keeps all colimits.

## Main definitions

* `SatakeTheory.repObjectsIso`: the two forms of the sheaves of representations.

## Main results

* `SatakeTheory.preservesFiniteCoproducts_toFamily`,
  `SatakeTheory.preservesFiniteCoproducts_valueFunctor`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsStatement DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks InfinityFoundations
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A functor that preserves small coproducts preserves finite ones. -/
theorem preservesFiniteCoproducts_of_small {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (h : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F) : PreservesFiniteCoproducts F :=
  ⟨fun n => have := h (ULift.{u} (Fin n))
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) F⟩

section Class

variable {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} {G : (sections k H : SSet.{u + 1}) ⟶ Q}

/-- Representations as objects over the set with one point, through their sections. -/
theorem repObjects_toSections (hG : G ≫ q = sectionsProj k H)
    (hg : (toSections k H ≫ G) ≫ q = ComoduleTuple.proj k H) :
    repObjects hg = nerveMap (degreeZeroPoint k H) ≫ toSectionsUnderlying k H ≫
      InfinityCat.underlyingMap G hG := by
  have h : toSectionsUnderlying k H ≫ InfinityCat.underlyingMap G hG ≫ (underlying q).ι =
      nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫
        toSections k H ≫ G := by
    rw [InfinityCat.underlyingMap_ι, toSectionsUnderlying, InfinityCat.fibreMap, Category.assoc,
      Subcomplex.lift_ι_assoc, Category.assoc, ← Category.assoc (underlyingIso k H).hom,
      underlyingIso_hom_ι]
  refine (cancel_mono (fibre q _).ι).1 ((repObjects_ι hg).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg (nerveMap (degreeZeroPoint k H) ≫ ·)
    ((Category.assoc _ _ _).trans h))).symm

/-- Representations as objects over the set with one point, up to homotopy. -/
theorem nerveToHo_repObjects (hG : G ≫ q = sectionsProj k H)
    (hg : (toSections k H ≫ G) ≫ q = ComoduleTuple.proj k H) :
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg)) = degreeZeroPoint k H ⋙
      toSectionsHo k H ⋙ mapHomotopyCategory ((truncation 2).map
        (InfinityCat.underlyingMap G hG)) := by
  rw [repObjects_toSections hG hg]
  refine (comp_nerveToHo_map (degreeZeroPoint k H) (toSectionsUnderlying k H ≫
    InfinityCat.underlyingMap G hG)).symm.trans ?_
  rw [mapHomotopyCategory_comp]
  rfl

/-- **Representations as objects over the set with one point**, up to homotopy. -/
def repObjectsIso (hG : G ≫ q = sectionsProj k H)
    (hg : (toSections k H ≫ G) ≫ q = ComoduleTuple.proj k H) :
    toComod k H ⋙ representationClass k H (InfinityCat.underlyingMap G hG) ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg)) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight degreeZeroPointIso _ ≪≫
    eqToIso (nerveToHo_repObjects hG hg).symm

/-- **The sheaves of representations keep finite sums.** -/
theorem preservesFiniteCoproducts_repObjects [Algebra.FiniteType k H]
    (hG : G ≫ q = sectionsProj k H)
    (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
    (hg : (toSections k H ≫ G) ≫ q = ComoduleTuple.proj k H) : PreservesFiniteCoproducts
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg))) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  have : (toComod k H).Additive := { }
  have : PreservesFiniteCoproducts (representationClass k H (InfinityCat.underlyingMap G hG)) :=
    preservesFiniteCoproducts_of_small fun J =>
      preservesColimitsOfShape_representationClass i hGe J
  have h := comp_preservesFiniteCoproducts (toComod k H)
    (representationClass k H (InfinityCat.underlyingMap G hG))
  exact ⟨fun n => @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ (repObjectsIso hG hg)
    (h.preserves n)⟩

end Class

section General

variable [Algebra.FiniteType k H] {S : Prestack k} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
  (ev : (V : SSet.{u + 1}) ⟶ Prestack.dgPoints S) [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj S))
  (hev : ev ≫ Prestack.dgPoints.algebra S = V.ι ≫ β)
  {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor S : SSet.{u + 1})}
  (hG : G ≫ Prestack.qcohProj S = sectionsProj k H)
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj S) (toSections k H ≫ G))
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hEc : ∀ x : (chainObjects ω V (Prestack.qcohProj S)) _⦋1⦌,
      IsCoCartesianEdge (Prestack.qcohProj S) ((chainObjects.toObject _).app _ x) →
        IsCoCartesianEdge (correspondenceFamily.proj ω β (moduleFamilyProj k))
          ((evaluatedFamily ev (leafRestriction hq) hp hev (leafRestriction_comp hq)
            (isCoCartesianEdge_leafRestriction hq)).app _ x))
  (ha : HasStepTuples (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))))

include hG hGe in
/-- **The functor keeps finite sums.** -/
theorem preservesFiniteCoproducts_toFamily : PreservesFiniteCoproducts
    (StepTuple.toFamily hV hg (evaluatedFamily ev (leafRestriction hq) hp hev
      (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq)) rfl hEc ha).toFiber := by
  have hσ := hV (σ := wholeVertex 0) fun _ _ => rfl
  let b := Prestack.dgPoints.algebra S
  have h : (partPoints.toPart hσ ≫ ev) ≫ b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) =
      vertexBase ω β (wholeVertex 0) := by
    refine Eq.trans ?_ (LanglandsTheory.vertexBase_eq ω β (wholeVertex 0)).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ lift (𝟙 _) _) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (partPoints.toPart hσ ≫ ·) hev).trans
      (partPoints.toPart_ι_assoc hσ β))
  obtain ⟨R, hR⟩ := MarkedPair.exists_restrict (q := moduleFamilyProj k) (g := b ▷ NFin.{u + 1})
    (t := NFin.pt.{u + 1} 1) (g' := fst _ Δ[0] ≫ vertexBase ω β (wholeVertex 0))
      (t' := stdSimplex.obj₀Equiv.symm 0) (partPoints.toPart hσ ≫ ev) (by
        rw [MarkedPair.baseAt_fst, MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
        refine Eq.trans (congrArg (_ ≫ ·) ?_) h
        rw [comp_lift, Category.comp_id, SSet.comp_const])
  obtain ⟨e⟩ := nonempty_toFiber_iso hV ev hp hq hev hg hEc ha hR
  have := hq.1
  have : Quasicategory (Prestack.QCoh S : SSet.{u + 1}) := quasicategory_fibre _ _
  have : InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
    innerFibration_of_quasicategory_nerve (D := FactorisationOperad.{u + 1}) _
  have : Quasicategory (tupleFibre ω β (moduleFamilyProj k) (wholeVertex 0)) :=
    quasicategory_fibre _ _
  have := MarkedPair.quasicategory_sectionsOver hp.1 (vertexBase ω β (wholeVertex 0))
  let T : (Prestack.QCoh S : SSet.{u + 1}) ⟶ tupleFibre ω β (moduleFamilyProj k) (wholeVertex 0) :=
    R ≫ toFibre ω β (moduleFamilyProj k) (wholeVertex 0)
  have hT : SSet.PreservesSmallColimits.{u} T :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_of_restrict b h hR)
      (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β _ _ hp).preservesSmallColimits
  have hN := preservesFiniteCoproducts_of_small (DiscreteDiagram.preservesCoproducts T
    (Prestack.isCocomplete_qcoh S) fun J hJ => (preservesSmallColimits_iff T).1 hT _ fun _ => hJ)
  have hM := preservesFiniteCoproducts_repObjects hG hGe hg.1
  let K := fibreToFiber (correspondenceFamily.proj ω β (moduleFamilyProj k))
    (nerveEquiv.symm (LanglandsTheory.UnitAssociative.steps.{u + 1} 1))
  have : K.IsEquivalence := isEquivalence_fibreToFiber _ _
  have hK : PreservesFiniteCoproducts K := ⟨fun _ => inferInstance⟩
  have hMNK := @comp_preservesFiniteCoproducts _ _ _ _ _ _ (nerveToHo ⋙ mapHomotopyCategory
    ((truncation 2).map (repObjects hg.1))) _ hM (@comp_preservesFiniteCoproducts _ _ _ _ _ _
      (mapHomotopyCategory ((truncation 2).map T)) K hN hK)
  exact ⟨fun n => @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
    ((Functor.associator _ _ _) ≪≫ e.symm) (hMNK.preserves n)⟩

end General

section Value

variable [Algebra.FiniteType k H] {S : Prestack k} {T : SSet.{u + 1}}
  {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k} {V : T.Subcomplex}
  {v : (V : SSet.{u + 1}) ⟶ S.points} (hv : v ≫ S.proj = V.ι ≫ a)
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj S))
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto (pullback.fst a (toAnimated k) ≫ ω) (dgPart a V)).obj (op ⦋n⦌))
  {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor S : SSet.{u + 1})}
  (hG : G ≫ Prestack.qcohProj S = sectionsProj k H)
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj S) (toSections k H ≫ G))
  (hW : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
  [Quasicategory (sheafFamily ω a)] (ht : HasTuples (indexFunctor (sheafFamily.proj ω a)))

include hG hGe in
/-- **Values at representations keep finite sums.** -/
theorem preservesFiniteCoproducts_valueFunctor :
    PreservesFiniteCoproducts (valueFunctor hv hp hpart hq hV hg hW hO ht).toFiber :=
  have : Quasicategory (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
    inferInstanceAs (Quasicategory (sheafFamily ω a))
  preservesFiniteCoproducts_toFamily hV (dgValue v hv) hp hq (dgValue_algebra v hv) hG hGe hg
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ hW hO hpart) ht.hasStepTuples

end Value

end SatakeTheory

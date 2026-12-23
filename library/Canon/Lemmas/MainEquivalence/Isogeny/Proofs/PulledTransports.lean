import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianSupport
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGenerators
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RegularVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationRetracts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StepVanishing
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf
import Canon.Lemmas.SatakeTheory.Existence.Proofs.UniqueSections

/-!
# Transports of colours along a map of groups

An integral map of reductive groups that splits arcs, such as an isogeny, maps the local Hecke
spaces of the first group to those of the second, and crystals pull back.  Pullback keeps transports
along the operators that order no steps.  It keeps all transports of the crystals of a family of
representations when the crystals of finite-dimensional representations vanish at the points of the
Grassmannian that do not lift to the first group.

## Main results

* `MainEquivalence.keepsTransports_localHeckePullback_of_isOrderless`
* `MainEquivalence.keepsTransports_comp_localHeckePullback`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial Opposite Limits InfinityCat
  MonoidalCategory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
  SatakeTheory.LocalHecke FactorisationOperation InfinityCat.mappingFibration
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.MainEquivalence (isogenyHom)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- Composites of maps that keep the coCartesian edges over an arrow keep them. -/
theorem keepsTransports_comp_map {D : Type u} [Category.{0} D] {A B C : SSet.{u}} {p : A ⟶ nerve D}
    {q : B ⟶ nerve D} {r : C ⟶ nerve D} {Φ : A ⟶ B} {Ψ : B ⟶ C} (hΦ : Φ ≫ q = p) {R S : D}
    {g : R ⟶ S} (h₁ : KeepsTransports p q Φ g) (h₂ : KeepsTransports q r Ψ g) :
    KeepsTransports p r (Φ ≫ Ψ) g := fun e he hec =>
  h₂ _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) e).trans he) (h₁ e he hec)

/-- A map with one step orders no steps. -/
theorem isOrderless_of_hasOneStep {Y Z : FactorisationOperad.{u + 1}} {g : Y ⟶ Z}
    (hg : HasOneStep g) : IsOrderless g := fun b j a a' h => by
  obtain ⟨⟨ha, hb, -⟩, ha', hb', -⟩ := g.meets_of_before b j a a' h
  exact g.before_irrefl b j a (hg a a' b b ha ha' hb hb' ▸ h)

/-- The join of different labels orders no steps. -/
theorem isOrderless_joinLabels {Z : FactorisationOperad.{u + 1}} (hZ : IsSeparate Z) :
    IsOrderless (joinLabels Z) := fun b j a a' h => by
  obtain ⟨ha, ha'⟩ := (joinLabels Z).meets_of_before b j a a' h
  have hb := (joinLabels Z).hecke_of_meets ha.2.choose ha.1
  refine (joinLabels Z).before_irrefl b j a ?_
  rwa [((meets_joinLabels hZ hb j).1 ha').trans ((meets_joinLabels hZ hb j).1 ha).symm] at h

/-- Edges of crystals on the local Hecke spaces with universal values are coCartesian. -/
theorem isCoCartesianEdge_of_isUniversalLocalEdge {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) {e : (localHeckeSheaves k H X) _⦋1⦌}
    (he : IsUniversalLocalEdge k H X e) : IsCoCartesianEdge (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) e :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_localHeckeSheaves hH) _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_dgLift (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1))
        he))

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)

/-- **Pullback along an integral map of groups keeps transports** along operators that order no
steps. -/
theorem keepsTransports_localHeckePullback_of_isOrderless (hi : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) {Y Z : FactorisationOperad.{u + 1}}
    {g : Y ⟶ Z} (hg : IsOrderless g) :
    KeepsTransports
      (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
        (automorphicPoints.toAlgebras k H₂ X))
      (sheafFamily.proj (automorphicPoints.toOperation k H₁ X)
        (automorphicPoints.toAlgebras k H₁ X))
      (localHeckePullback hφ X) g := fun _ he hec =>
  isCoCartesianEdge_of_isUniversalLocalEdge hH₁
    (isUniversalLocalEdge_localHeckePullback_of_orderless hφ (leftFibrations_chains (X := X) hH₁).1
      (leftFibrations_chains (X := X) hH₂).1 hi hH₁ hH₂ (fun c a a' ⟨j, hj⟩ => hg c j a a' hj) he
        (isUniversalLocalEdge_of_isCoCartesianEdge hH₂ hec))

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {W : Prestack k} {η : classifyingPoints k Hd ⟶ W.obj}

/-- **The crystals at the steps of representations** vanish off the lifts when the crystals of
finite-dimensional ones do. -/
theorem colourCrystal_mem_of_hasStepsIn (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (hHd : IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {F : spectralSpace X W ⟶ representationPoints X W}
    (hF : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry F).left ≫ pullback.fst _ _ = tightValue X W)
    {T : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k Hd))) ⥤ sheafColours W}
    (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k Hd))) ⊣ T)
    (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
    (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X))]
    {Φ : representationFamily X W ⟶ localHeckeSheaves k H₂ X}
    (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X) = representationFamily.proj X W)
    (hk : ∀ {Y Z : FactorisationOperad.{u + 1}} (g : Y ⟶ Z), KeepsTransports
      (representationFamily.proj X W) (sheafFamily.proj _ _) Φ g)
    (hc : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hv : ∀ (V : FDComod.{u, u} k Hd) (F : (representationFamily X W : SSet.{u + 1}) _⦋0⦌),
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F → ∀ hM,
        grassmannianRestriction (n := 0) (Φ.app _ F) hM ∈
          zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂)))
    {Y : FactorisationOperad.{u + 1}}
    {x : (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hx : HasStepsIn (indexFunctor (representationFamily.proj X W)) ((stepObjects X
      (toSkeleton (T.obj (𝟙_ _)))).inverseImage (mapHo (restrictToClasses F))) Y
        (HomotopyCategory.mk x.1)) {a : Fin Y.index.card} (ha : IsSingleStep Y a) :
    (colourCrystal hL₂ hH₂ Y a).app _ ((InfinityCat.fibreMap Φ hΦ _).app _ x) ∈
      zeroCrystals _ (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y a))) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_representationFamily X W
  have := hp.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_localHeckeSheaves (X := X) hH₂
  obtain ⟨v, ψ, hψ⟩ := hasLifts_indexFunctor hp (stepAt a ha) (x := HomotopyCategory.mk x.1)
    (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 x.2))
  have hv' := hx a ha ψ hψ
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  have := hψ.toIsHomLift
  have hv₁ := IsHomLift.codomain_eq (indexFunctor (representationFamily.proj X W)) (stepAt a ha) ψ
  let v₁ : (fibre (representationFamily.proj X W) (nerveEquiv.symm (steps.{u + 1} 1)) :
    SSet.{u + 1}) _⦋0⦌ := ⟨v, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective hv₁)⟩
  refine colourCrystal_mem_of_stepAt hφ hL₁ hL₂ hH₁ hH₂ ha
    (v := (InfinityCat.fibreMap Φ hΦ _).app _ v₁)
    (KeepsTransports.keepsAt hp hΦ (hk (stepAt a ha)) _ ψ hψ) ?_
  refine colourCrystal_mem_of_stepObjects hF hL₂ hHd hH₂ hη adj hΦ (hc _) (fun V A hA => ?_) hv'
  have hM := (vertex_mem_fibre_iff _ _ _).1 ((InfinityCat.fibreMap Φ hΦ _).app _ A).2
  exact colourCrystal_mem_of_grassmannianRestriction hφ hL₁ hL₂ hH₂ (n := 0) hM (hv V A.1 hA hM)

/-- **Pullback keeps the transports of colours** from representations whose crystals vanish at the
points of the Grassmannian that do not lift. -/
theorem keepsTransports_comp_localHeckePullback (ha : SplitsArcs φ X)
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (hHd : IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {Φ : representationFamily X W ⟶ localHeckeSheaves k H₂ X}
    (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X) = representationFamily.proj X W)
    (hk : ∀ {Y Z : FactorisationOperad.{u + 1}} (g : Y ⟶ Z), KeepsTransports
      (representationFamily.proj X W) (sheafFamily.proj _ _) Φ g)
    (hc : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hv : ∀ (V : FDComod.{u, u} k Hd) (F : (representationFamily X W : SSet.{u + 1}) _⦋0⦌),
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F → ∀ hM,
        grassmannianRestriction (n := 0) (Φ.app _ F) hM ∈
          zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂)))
    {Y Z : FactorisationOperad.{u + 1}} (g : Y ⟶ Z) : KeepsTransports
      (representationFamily.proj X W) (sheafFamily.proj (automorphicPoints.toOperation k H₁ X)
        (automorphicPoints.toAlgebras k H₁ X)) (Φ ≫ localHeckePullback hφ X) g := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_representationFamily X W
  have hq₁ := isCoCartesianFibration_localHeckeSheaves (X := X) hH₁
  have hq₂ := isCoCartesianFibration_localHeckeSheaves (X := X) hH₂
  have := hp.1
  have := hq₁.1
  have := hq₂.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_localHeckeSheaves (X := X) hH₁
  have := quasicategory_localHeckeSheaves (X := X) hH₂
  have hL₁ := (leftFibrations_chains (X := X) hH₁).1
  have hL₂ := (leftFibrations_chains (X := X) hH₂).1
  obtain ⟨F, hF⟩ := exists_toRepresentations X W (isEquivalence_toAnimated k) hη.2.1.2.1
  obtain ⟨T, adj, -⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k)
    (pointSlice.toBase W (η.left.app _ (trivialTorsor k Hd))) (pointSlice.leftFibrations_points W _)
      (isAffineMorphism_trivialTorsor hη).1
  have hΦ' : (Φ ≫ localHeckePullback hφ X) ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H₁ X) (automorphicPoints.toAlgebras k H₁ X) =
        representationFamily.proj X W := (Category.assoc _ _ _).trans hΦ
  have hk' {Y Z : FactorisationOperad.{u + 1}} {g : Y ⟶ Z} (hg : IsOrderless g) :
      KeepsTransports (representationFamily.proj X W) (sheafFamily.proj
        (automorphicPoints.toOperation k H₁ X) (automorphicPoints.toAlgebras k H₁ X))
          (Φ ≫ localHeckePullback hφ X) g := keepsTransports_comp_map hΦ (hk g)
    (keepsTransports_localHeckePullback_of_isOrderless hφ hi hH₁ hH₂ hg)
  let 𝒱 := (stepObjects X (toSkeleton (T.obj (𝟙_ _)))).inverseImage (mapHo (restrictToClasses F))
  have hm ⦃x : ((truncation 2).obj (representationFamily X W)).HomotopyCategory⦄
      (hx : HasStepsIn (indexFunctor (representationFamily.proj X W)) 𝒱 (steps 2) x) :
      KeepsAt (indexFunctor (representationFamily.proj X W)) (indexFunctor
        (sheafFamily.proj (automorphicPoints.toOperation k H₁ X)
          (automorphicPoints.toAlgebras k H₁ X))) (mapHo (Φ ≫ localHeckePullback hφ X))
            (convolveSteps 1) x := by
    intro y θ hθ
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq θ
    have := hθ.toIsHomLift
    have he := SatakeTheory.app_edge_of_isHomLift (representationFamily.proj X W) e (convolveSteps 1)
    have hec := SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hp e (convolveSteps 1)
    have hx₁ := IsHomLift.domain_eq (indexFunctor (representationFamily.proj X W))
      (convolveSteps.{u + 1} 1) (HomotopyCategory.homMk e.toTruncated)
    let x₁ : (fibre (representationFamily.proj X W) (nerveEquiv.symm (steps.{u + 1} 2)) :
      SSet.{u + 1}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective hx₁)⟩
    have he' : (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
        (automorphicPoints.toAlgebras k H₂ X)).app _ (Φ.app _ e.edge) =
          ComposableArrows.mk₁ (convolveSteps 1) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) e.edge).trans he
    have key := isUniversalLocalEdge_localHeckePullback_of_convolveSteps hφ hL₁ hL₂ ha hi hH₁ hH₂
      he' (isUniversalLocalEdge_of_isCoCartesianEdge hH₂ (hk _ e.edge he hec))
      (x := (InfinityCat.fibreMap Φ hΦ _).app _ x₁) ((SSet.δ_naturality_apply Φ 1 e.edge).symm.trans
        (congrArg (Φ.app _) e.src_eq)) fun a => colourCrystal_mem_of_hasStepsIn hφ hH₁ hH₂ hHd hη hF
          adj hL₁ hL₂ hΦ hk hc hv hx ⟨rfl, rfl⟩
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map (Φ ≫ localHeckePullback hφ X))
      (isCoCartesianEdge_of_isUniversalLocalEdge hH₁ key) (convolveSteps 1)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ' _) e.edge).trans he)
  have hK : KeptGenerators (indexFunctor (representationFamily.proj X W)) (indexFunctor
      (sheafFamily.proj (automorphicPoints.toOperation k H₁ X)
        (automorphicPoints.toAlgebras k H₁ X))) (mapHo (Φ ≫ localHeckePullback hφ X)) 𝒱 :=
    { keepsAt_of_hasOneStep := fun _ _ g _ _ hg x =>
        KeepsTransports.keepsAt hp hΦ' (hk' (isOrderless_of_hasOneStep hg)) x
      keepsAt_joinLabels := fun d hd hdc x _ =>
        KeepsTransports.keepsAt hp hΦ' (hk' (isOrderless_joinLabels fun _ => hdc)) x
      keepsAt_convolve := hm
      isRetractOfSteps := fun Z hZ y hy => isRetractOfSteps_representationFamily hF hη.2.1.2.1
        (splitsProducts_trivialTorsor hHd hη adj) hZ hy }
  exact hK.keepsTransports hp hq₁ (isDetectedOnStrata_localHeckeSheaves hH₁) hΦ' g

end MainEquivalence

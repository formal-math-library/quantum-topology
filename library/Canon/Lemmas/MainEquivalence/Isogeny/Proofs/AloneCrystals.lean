import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.MainEquivalence.Isogeny.ColourlessModules
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneColourValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedValues
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.UnitColour
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Sections of colours of half-twisted crystals, for restricted representations

A Satake map `S` for the representations of a group gives one for those of another group that
restrict to them.  Over modules with new labels alone the families over the sources of the two maps
agree.  So the universal colours at half-twisted crystals, for the second map, are the right adjoint
of restriction at those for `S`.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_toAloneColours_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory Opposite
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral MainEquivalence

noncomputable section

/-- Inverse isomorphisms over a base are adjoint over it. -/
theorem InfinityCat.Adjunction.isOver_ofIso {B : SSet.{u}} {C D : SSet.QCat.{u}} {m : C.obj ⟶ B}
    {n : D.obj ⟶ B} {F : C ⟶ D} {G : D ⟶ C} (h : F.hom ≫ G.hom = 𝟙 _) (h' : G.hom ≫ F.hom = 𝟙 _)
    (hF : F.hom ≫ n = m) : (Adjunction.ofIso F G h h').IsOver m n :=
  have hG : G.hom ≫ m = n := by rw [← hF, reassoc_of% h']
  ⟨hF, hG, rfl, rfl,
    ⟨fst _ _ ≫ F.hom, by rw [Category.assoc, hF], whiskerLeft_fst_assoc _ _ _,
      (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm, whiskerLeft_fst_assoc _ _ _⟩,
    ⟨fst _ _ ≫ G.hom, by rw [Category.assoc, hG],
      (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
      whiskerLeft_fst_assoc _ _ _, whiskerLeft_fst_assoc _ _ _⟩⟩

namespace SatakeTheory

/-- Modules without labels have pullbacks to new labels. -/
theorem exists_isRestrictedTo {E N : SSet.{u}} {q : E ⟶ nerve PlainOperator.{u}}
    (hq : IsCoCartesianFibration q)
    (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))) :
    ∃ ρ, IsRestrictedTo q i ρ := by
  obtain ⟨e, he⟩ := exists_isTransportOf hq (Functor.whiskerLeft (NewLabels.over _)
    LabelledOperator.toRelabel) (snd _ _ ≫ i ≫ (fibre _ _).ι) (fst (nerve AloneLabels.{u}) N) (by
      rw [Category.assoc, Category.assoc]
      exact (congrArg (snd _ _ ≫ i ≫ ·) (fibre_ι_comp _ _)).trans ((comp_const _ _).trans
        ((congrArg (fst _ N ≫ ·) (nerveMap_const _)).trans (comp_const _ _)).symm))
  exact ⟨pullback.lift e (fst _ _) he.comp_eq, pullback.lift_snd _ _ _, by rwa [pullback.lift_fst]⟩

section Restrict

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {W W' : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (r : W ⟶ W')

variable (hχ S) in
/-- The representations in the family over the sources of a map of colours are restricted. -/
def restrictSources : satakeFamily hχ (representationRestriction X r ≫ S) ⟶ satakeFamily hχ S :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ representationRestriction X r)
    (by rw [pullback.condition, Category.assoc])

/-- Restriction lies over the operators. -/
theorem restrictSources_proj :
    restrictSources hχ S r ≫ satakeFamily.proj hχ S = satakeFamily.proj hχ _ :=
  pullback.lift_fst_assoc _ _ _ _

/-- Restriction keeps coCartesian edges. -/
theorem isCoCartesianEdge_restrictSources
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {e : (satakeFamily hχ (representationRestriction X r ≫ S)) _⦋1⦌}
    (he : IsCoCartesianEdge (satakeFamily.proj hχ _) e) :
    IsCoCartesianEdge (satakeFamily.proj hχ S) ((restrictSources hχ S r).app _ e) := by
  have hr := preservesValuesAndColimits_representationRestriction X r
  have hS' := preservesValuesAndColimits_comp hr hS
  refine isCoCartesianEdge_satakeFamily hχ hS hG hL hA _ ?_ ?_
  · rw [← NatTrans.comp_app_apply, restrictSources, pullback.lift_fst]
    exact ModuleFibre.isCoCartesianEdge_fst_satakeFamily hS' hG hL hA e he
  · have hR := isCoCartesianFibration_representationFamily X W
    rw [← NatTrans.comp_app_apply, restrictSources, pullback.lift_snd,
      isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR]
    exact hr.choose_spec.1 _ (isLocallyCoCartesianEdge_satakeFamily_colour hχ hS' hG hL hA e he)

end Restrict

namespace CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {W W' : Prestack k} (r : W ⟶ W') {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {i' : (halfTwisted L : SSet.{u + 1}) ⟶ fibre
    (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S)))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))} {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **The universal colours at half-twisted crystals, for restricted representations**, are the
right adjoint of restriction at those for the smaller group. -/
theorem equivalent_toAloneColours_satakeFamily (hH : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hi' : i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫
      pullback.fst _ (representationRestriction X r ≫ S) =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (Y' : OrbitEmbedding (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S)))
      (representationFamily.proj X W')
      (pullback.fst _ _ ≫ pullback.snd _ (representationRestriction X r ≫ S)) (i'.app _ A))
    {h' : Quasicategory (aloneColours (representationFamily.proj X W'))}
    {h : Quasicategory (aloneColours (representationFamily.proj X W))}
    {P : (⟨_, h⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h'⟩} {adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (pulledMap _ (representationRestriction_proj X r) _)) P}
    (hP : adj.IsOver (pullback.snd _ _) (pullback.snd _ _)) :
    AreNaturallyEquivalentOver (pullback.snd _ _)
      (_ ◁ (i' ≫ fibreMap Y'.map Y'.map_proj _) ≫ toAloneColours _)
      (_ ◁ (i ≫ fibreMap Y.map Y.map_proj _) ≫ toAloneColours _ ≫ P.hom) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  replace hG := hG L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hS' := preservesValuesAndColimits_comp
    (preservesValuesAndColimits_representationRestriction X r) hS
  have hR := isCoCartesianFibration_representationFamily X W
  have hR' := isCoCartesianFibration_representationFamily X W'
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hQ' := isCoCartesianFibration_satakeFamily hχ hS' hG hL hA
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq' : IsCoCartesianFibration
      (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S))) :=
    .of_isPullback (.of_hasPullback _ _) hQ'
  let g := pulledMap _ (restrictSources_proj (hχ := hχ) (S := S) r)
    (nerveMap PlainOperator.toHecke.{u + 1})
  have hg : g ≫ plainProj _ = plainProj _ := pullback.lift_snd _ _ _
  have hg₁ : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ restrictSources hχ S r :=
    pullback.lift_fst _ _ _
  have hgc (e) (he : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ _)) e) :
      IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) (g.app _ e) :=
    isCoCartesianEdge_pulledMap hQ' _ (fun _ => isCoCartesianEdge_restrictSources r hS hG hL hA) he
  -- over new labels alone, `g` has an inverse
  let t := nerveMap (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙
    LabelledOperator.relabel)
  have ht : (t ≫ nerveMap PlainOperator.toHecke) ≫ nerveMap HeckeActionOperad.algebraPart =
      SSet.const (ComposableArrows.mk₀ (PlainOperator.moduleObject 0).points) :=
    nerveMap_const _
  have s := isPullback_satakeFamily hS.choose rfl
    ((IsPullback.of_hasPullback (plainProj (satakeFamily.proj hχ S)) t).paste_horiz
      (.of_hasPullback _ _)) ht
  have s' := isPullback_satakeFamily hS'.choose rfl
    ((IsPullback.of_hasPullback (plainProj (satakeFamily.proj hχ _)) t).paste_horiz
      (.of_hasPullback _ _)) ht
  let F := pulledMap g hg t
  have hF₁ : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g := pullback.lift_fst _ _ _
  have hF₂ : F ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let e := s'.isoIsPullback _ _ s
  have he : e.hom = F := s.hom_ext
    (by rw [s'.isoIsPullback_hom_fst, Category.assoc, Category.assoc, reassoc_of% hF₁,
      reassoc_of% hg₁, restrictSources, pullback.lift_fst])
    (by rw [s'.isoIsPullback_hom_snd, hF₂])
  have hFG : F ≫ e.inv = 𝟙 _ := he ▸ e.hom_inv_id
  have := hR.1
  have := hq.1
  have := (hq.of_isPullback (.of_hasPullback _ t)).1
  have := (hq'.of_isPullback (.of_hasPullback _ t)).1
  have hE := quasicategory_of_innerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S)) t)
  have hE' := quasicategory_of_innerFibration
    (pullback.snd (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S))) t)
  have hadj := Adjunction.isOver_ofIso (C := ⟨_, hE'⟩) (D := ⟨_, hE⟩) (F := ObjectProperty.homMk F)
    (G := ObjectProperty.homMk e.inv) hFG (he ▸ e.inv_hom_id) hF₂
  -- modules without labels
  have hy : i' ≫ (fibre _ _).ι ≫ g = i ≫ (fibre _ _).ι := by
    have hf : (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ moduleVertex).ι) ≫
        globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.algebraPart =
          SSet.const (ComposableArrows.mk₀ (PlainOperator.moduleObject 0).points) :=
      (Category.assoc _ _ _).trans ((_ ≫= (Category.assoc _ _ _).symm.trans
        ((fibre_ι_comp _ moduleVertex =≫ _).trans (const_comp _ _))).trans (comp_const _ _))
    refine pullback.hom_ext ((existsUnique_satakeFamily_lift hS.choose rfl hf).unique ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hg₁, restrictSources,
        pullback.lift_fst]
      exact hi'
    · exact (Category.assoc _ _ _).trans ((_ ≫= Category.assoc _ _ _).trans hi)
    · rw [Category.assoc, Category.assoc, Category.assoc]
      exact (i' ≫= (_ ≫= hg)).trans (((i' ≫= fibre_ι_comp _ _).trans (comp_const _ _)).trans
        ((i ≫= fibre_ι_comp _ _).trans (comp_const _ _)).symm)
  obtain ⟨ρ, hρ⟩ := exists_isRestrictedTo hq i
  obtain ⟨ρ', hρ'⟩ := exists_isRestrictedTo hq' i'
  refine equivalent_toAloneColours Y' Y hq' hR' hq hR
    (plainPart_colours (satakeFamily_colours_proj hχ hS))
    (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (fun P => exists_value_satakeFamily hχ hS hG hL hA (PlainOperator.forgetColours.app P)
      (fun _ => rfl) Function.bijective_id _) hg hgc
    (representationRestriction_proj X r) ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app hy (op ⦋0⦌)) A) hP hadj hρ' hρ ?_
  · rw [reassoc_of% hg₁, Category.assoc, restrictSources, pullback.lift_snd]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · have h₁ := (hρ'.2.comp_over hg hgc).equivalent hq hρ.2 (by
      rw [Category.assoc, Category.assoc, hy]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _)
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right e.inv hadj.2.1
      (areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ t) hq (F := ρ' ≫ F) (G := ρ)
        (by rw [Category.assoc, hF₂, hρ.1, hρ'.1])
        (by rwa [Category.assoc, hF₁, ← Category.assoc]))
    rwa [Category.assoc, hFG, Category.comp_id] at h₂

end CoarseFunctor

end SatakeTheory

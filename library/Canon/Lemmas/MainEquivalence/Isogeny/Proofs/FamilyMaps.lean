import Canon.Lemmas.SatakeTheory.Tori.Proofs.ScalarMaps

/-!
# Maps of automorphic families over the sources of Satake maps

Two Satake maps `S₁` and `S₂` with the same sources give families of half-twisted crystals for two
groups whose colours are these sources.  Let a map `Ξ` from the second family to the half-twisted
crystals of the first group, over the operators of Hecke actions, be `S₁` on colours.  It gives a
map of the families that keeps the colours strictly, and keeps the values of operations and the
colimits that `Ξ` keeps.

## Main results

* `SatakeTheory.MainEquivalence.exists_satakeFamily_map`: the map of the families.
* `SatakeTheory.MainEquivalence.exists_plainMap_of_colourMap`: the map of their parts without scalars.
* `SatakeTheory.MainEquivalence.exists_plainMap_of_colours`: the map given by one of half-twisted
  crystals of the two groups.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {W : Prestack k}
  {S₁ : representationFamily X W ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hS₁ : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₁ X)
    S₁)
  (hS₂ : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₂ X)
    S₂)

/-- Maps into a fibre of the part without scalars. -/
theorem comp_fibre_plainPart {A K : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {Y : PlainOperator.{u + 1}} (f : K ⟶ fibre (plainProj Q) (nerveEquiv.symm Y)) :
    (f ≫ (fibre _ _).ι ≫ pullback.fst _ _) ≫ Q =
      SSet.const (nerveEquiv.symm (PlainOperator.toHecke.obj Y)) :=
  (Category.assoc _ _ _).trans ((f ≫= ((Category.assoc _ _ _).trans ((_ ≫= pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans ((fibre_ι_comp (plainProj Q) (nerveEquiv.symm Y) =≫ _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))))).trans
        (SSet.comp_const _ _))

/-- Equivalent maps into the part without scalars. -/
theorem areNaturallyEquivalent_fibre_plainPart {A K : SSet.{u + 1}}
    {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} [InnerFibration Q]
    {s : (nerve PlainOperator.{u + 1}) _⦋0⦌}
    {f g : K ⟶ fibre (plainProj Q) s}
    (h : AreNaturallyEquivalentOver Q (f ≫ (fibre _ s).ι ≫ pullback.fst _ _)
      (g ≫ (fibre _ s).ι ≫ pullback.fst _ _)) : AreNaturallyEquivalent f g := by
  have : InnerFibration (plainProj Q) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  have hs : ∀ f : K ⟶ fibre (plainProj Q) s, f ≫ (fibre _ s).ι ≫ plainProj Q = SSet.const s :=
    fun f => (f ≫= fibre_ι_comp _ _).trans (SSet.comp_const _ _)
  have h' := areNaturallyEquivalentOver_of_fst (p := Q) (m := nerveMap PlainOperator.toHecke)
    (f := f ≫ (fibre _ s).ι) (g := g ≫ (fibre _ s).ι) (by simpa only [Category.assoc] using h)
    ((Category.assoc _ _ _).trans ((hs f).trans ((hs g).symm.trans (Category.assoc _ _ _).symm)))
  obtain ⟨t, t₀, t₁, tq, ht⟩ := h'.exists_invertibleTransformation
  exact areNaturallyEquivalent_fibre t t₀ t₁ (tq.trans ((_ ≫= (Category.assoc _ _ _).trans
    (hs f)).trans (SSet.comp_const _ _))) ht

section Colours

variable {Ξ : satakeFamily hχ₂ S₂ ⟶ (globalAutomorphicFamily χ₁ hχ₁ : SSet.{u + 1})}
  (hΞ : Ξ ≫ globalAutomorphicFamily.proj χ₁ hχ₁ = satakeFamily.proj hχ₂ S₂)
  (hΞc : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X)
    (Ξ ≫ globalAutomorphicFamily.keepColours χ₁ hχ₁) (pullback.snd _ S₂ ≫ S₁))

include h₁ hΞ hΞc in
omit [ConnectedSpace (PrimeSpectrum H₂)] in
/-- **The map of the families over the sources** that keeps colours strictly. -/
theorem exists_satakeFamily_map : ∃ Ψ : satakeFamily hχ₂ S₂ ⟶ satakeFamily hχ₁ S₁,
    AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ₁ hχ₁) Ξ (Ψ ≫ pullback.fst _ S₁) ∧
    Ψ ≫ pullback.snd _ S₁ = pullback.snd _ S₂ ∧
    Ψ ≫ satakeFamily.proj hχ₁ S₁ = satakeFamily.proj hχ₂ S₂ := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) h₁
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₁ χ₁ hχ₁
  have hq := isCoCartesianFibration_automorphicFamily_of_global χ₁ hχ₁ hL hA
  have := hq.1
  obtain ⟨c, hcb, hcp, hcc⟩ := exists_strict_structure
    (globalAutomorphicFamily.keepColours_proj χ₁ hχ₁)
    (isIsofibration_keepColours hχ₁ (hG L₁ χ₁ hχ₁) hL hA) Ξ (s := pullback.snd _ S₂ ≫ S₁) hΞc
  refine ⟨pullback.lift c (pullback.snd _ S₂) hcc, ?_, pullback.lift_snd _ _ _, ?_⟩
  · rwa [pullback.lift_fst]
  · rw [pullback.lift_fst_assoc, hcp, hΞ]

include h₁ h₂ hS₁ hS₂ in
/-- Such a map preserves the colimits over an operator that the given one preserves. -/
theorem preservesSmallColimits_satakeFamily_map {Φ : satakeFamily hχ₂ S₂ ⟶ satakeFamily hχ₁ S₁}
    (hΦΞ : AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ₁ hχ₁) Ξ
      (Φ ≫ pullback.fst _ S₁)) (hΦc : Φ ≫ pullback.snd _ S₁ = pullback.snd _ S₂)
    (hΦ : Φ ≫ satakeFamily.proj hχ₁ S₁ = satakeFamily.proj hχ₂ S₂)
    {s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}
    (hl : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Ξ hΞ s)) :
    SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s) := by
  obtain ⟨hL₂, hG₂⟩ := leftFibrations_chains (X := X) h₂
  have hA₁ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₁ χ₁ hχ₁
  have hA₂ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₂ χ₂ hχ₂
  have := (isCoCartesianFibration_satakeFamily hχ₂ hS₂ (hG₂ L₂ χ₂ hχ₂) hL₂ hA₂).1
  have := hA₁.1
  have hs := (preservesSmallColimits_satakeFamily h₂ hS₂ (hχ := hχ₂) s).1
  have hΦ₁ : (Φ ≫ pullback.fst _ S₁) ≫ globalAutomorphicFamily.proj χ₁ hχ₁ =
    satakeFamily.proj hχ₂ S₂ ≫ 𝟙 _ :=
      (Category.assoc _ _ _).trans (hΦ.trans (Category.comp_id _).symm)
  have h₃ : SSet.PreservesSmallColimits.{u} (fibreMapOver (𝟙 (nerve HeckeActionOperad.{u + 1})) Ξ
    (hΞ.trans (Category.comp_id _).symm) s) := hl
  have h₄ := preservesSmallColimits_of_equivalent hΦ₁ hΦΞ h₃
  exact preservesSmallColimits_to_satakeFamily h₁ hS₁ (q := satakeFamily.proj hχ₂ S₂)
    (i := 𝟙 (nerve HeckeActionOperad.{u + 1})) (z := Φ) (t := s)
    (hΦ.trans (Category.comp_id _).symm) hΦ₁
    ((hΦc =≫ _).trans (satakeFamily_colours_proj hχ₂ hS₂)) h₄
    (preservesSmallColimits_congr hΦc (Category.id_comp _) _ hs)

include h₁ h₂ hS₁ hS₂ hΞ hΞc in
/-- **The map of the parts without scalars**: it keeps the values of operations and the colimits
that the given map keeps, the colours strictly, and crystals on the bundles up to equivalence. -/
theorem exists_plainMap_of_colourMap
    (hΞV : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
      IsCoCartesianEdge (globalAutomorphicFamily.proj χ₁ hχ₁)
        (Ξ.app _ ((pullback.fst _ _ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ _).app _ e)))
    (hΞl : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Ξ hΞ s))
    {κ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : ∀ j : (halfTwisted L₂ : SSet.{u + 1}) ⟶ satakeFamily hχ₂ S₂, j ≫ pullback.fst _ S₂ =
        globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι →
      AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ₁ hχ₁) (j ≫ Ξ)
        (κ ≫ globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι)) :
    ∃ (Ψ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ plainPart (satakeFamily.proj hχ₁ S₁))
      (hΨ : Ψ ≫ plainProj (satakeFamily.proj hχ₁ S₁) = plainProj (satakeFamily.proj hχ₂ S₂)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₁ S₁)) (Ψ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Ψ hΨ s)) ∧
      Ψ ≫ pullback.fst _ _ ≫ pullback.snd _ S₁ = pullback.fst _ _ ≫ pullback.snd _ S₂ ∧
      ∀ (i₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₂ S₂))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₂ =
          globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι)
        (i₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₁ S₁))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₁ =
          globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι),
        AreNaturallyEquivalent (i₂ ≫ InfinityCat.fibreMap Ψ hΨ _) (κ ≫ i₁) := by
  obtain ⟨Φ, hΦΞ, hΦc, hΦp⟩ := exists_satakeFamily_map h₁ hΞ hΞc
  obtain ⟨hL₁, hG₁⟩ := leftFibrations_chains (X := X) h₁
  obtain ⟨hL₂, hG₂⟩ := leftFibrations_chains (X := X) h₂
  have hA₁ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₁ χ₁ hχ₁
  have hA₂ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₂ χ₂ hχ₂
  have hF₁ := isCoCartesianFibration_satakeFamily hχ₁ hS₁ (hG₁ L₁ χ₁ hχ₁) hL₁ hA₁
  have hF₂ := isCoCartesianFibration_satakeFamily hχ₂ hS₂ (hG₂ L₂ χ₂ hχ₂) hL₂ hA₂
  have := hF₁.1
  have := hF₂.1
  have := hA₁.1
  have := hA₂.1
  let Ψ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ plainPart (satakeFamily.proj hχ₁ S₁) :=
    pullback.lift (pullback.fst _ _ ≫ Φ) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((_ ≫= hΦp).trans pullback.condition))
  have hΨ₁ : Ψ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ := pullback.lift_fst _ _ _
  have hΨ : Ψ ≫ plainProj (satakeFamily.proj hχ₁ S₁) = plainProj (satakeFamily.proj hχ₂ S₂) :=
    pullback.lift_snd _ _ _
  refine ⟨Ψ, hΨ, fun e he => ?_, fun s => ?_, ?_, fun i₂ hi₂ i₁ hi₁ => ?_⟩
  · have he' := hF₂.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he
    have h₃ := (CatTransfer.isCoCartesianEdge_app_iff hA₁ hΦΞ _).1 (hΞV e he)
    have h₄ := isCoCartesianEdge_satakeFamily_colours hχ₂ hS₂ (hG₂ L₂ χ₂ hχ₂) hL₂ hA₂ _ he'
    have h₅ : IsCoCartesianEdge (satakeFamily.proj hχ₁ S₁)
        (Φ.app _ ((pullback.fst (satakeFamily.proj hχ₂ S₂)
          (nerveMap PlainOperator.toHecke)).app _ e)) :=
      isCoCartesianEdge_satakeFamily hχ₁ hS₁ (hG₁ L₁ χ₁ hχ₁) hL₁ hA₁ _ h₃
        (Eq.mpr (congrArg (IsCoCartesianEdge (representationFamily.proj X W))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hΦc (op ⦋1⦌)) _)) h₄)
    exact .of_isPullback (IsPullback.of_hasPullback _ _)
      (Eq.mpr (congrArg (IsCoCartesianEdge (satakeFamily.proj hχ₁ S₁))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ (op ⦋1⦌)) e)) h₅)
  · obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
      (satakeFamily.proj hχ₁ S₁) (nerveMap PlainOperator.toHecke)) (s := s) rfl
    obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
      (satakeFamily.proj hχ₂ S₂) (nerveMap PlainOperator.toHecke)) (s := s) rfl
    have h : InfinityCat.fibreMap Ψ hΨ s = e₂.hom ≫ InfinityCat.fibreMap Φ hΦp _ ≫ e₁.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre (satakeFamily.proj hχ₁ S₁) _).ι]
      simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι, he₁, reassoc_of% he₂,
        Subcomplex.lift_ι_assoc, hΨ₁]
    let t := (nerveMap PlainOperator.toHecke).app _ s
    have := quasicategory_fibre (satakeFamily.proj hχ₁ S₁) t
    have := quasicategory_fibre (satakeFamily.proj hχ₂ S₂) t
    have i₁ := isEquivalence_of_isIso e₁.inv
    have i₂ := isEquivalence_of_isIso e₂.inv
    have := i₁.2.1
    have := i₂.2.1
    have i₃ := isEquivalence_of_isIso e₂.hom
    rw [h]
    exact PresentableObj.preservesSmallColimits_comp i₃.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_satakeFamily_map h₁ h₂ hS₁
        hS₂ hΞ hΦΞ hΦc hΦp (hΞl _)) i₁.preservesSmallColimits)
  · rw [← Category.assoc, hΨ₁, Category.assoc, hΦc]
  · refine areNaturallyEquivalent_fibre_plainPart (areNaturallyEquivalentOver_of_card_eq_zero hS₁
      (Y := PlainOperator.toHecke.obj (PlainOperator.moduleObject 0)) rfl ?_ ?_ ?_)
    · exact comp_fibre_plainPart _
    · exact comp_fibre_plainPart _
    · have h : (i₂ ≫ InfinityCat.fibreMap Ψ hΨ _) ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
          (i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _) ≫ Φ := by
        simp only [InfinityCat.fibreMap, Category.assoc, Subcomplex.lift_ι_assoc, hΨ₁]
      rw [h, Category.assoc]
      refine CatTransfer.areNaturallyEquivalentOver_trans hA₁
        (CatTransfer.areNaturallyEquivalentOver_symm hA₁
          (CatTransfer.areNaturallyEquivalentOver_comp_left _ hΦΞ)) ?_
      have h₄ := congrArg (κ ≫ ·) hi₁
      simp only [Category.assoc] at h₄ ⊢
      refine h₄ ▸ ?_
      have h₅ := hκ (i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _) (by
        simpa only [Category.assoc] using hi₂)
      simpa only [Category.assoc] using h₅

end Colours

variable {J : (automorphicFamily k H₂ X : SSet.{u + 1}) ⟶ automorphicFamily k H₁ X}
  (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁ (S₂ ≫ J))
  {b : (globalAutomorphicFamily χ₂ hχ₂ : SSet.{u + 1}) ⟶ globalAutomorphicFamily χ₁ hχ₁}
  (hb : b ≫ globalAutomorphicFamily.proj χ₁ hχ₁ = globalAutomorphicFamily.proj χ₂ hχ₂)
  (hbJ : b ≫ globalAutomorphicFamily.keepColours χ₁ hχ₁ =
    globalAutomorphicFamily.keepColours χ₂ hχ₂ ≫ J)

include h₁ h₂ hS₁ hS₂ hS hb hbJ in
/-- **The map of the parts without scalars** given by a map `b` of half-twisted crystals that is `J`
on colours, when `S₁ ≅ S₂ ≫ J`. -/
theorem exists_plainMap_of_colours
    (hbV : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
      IsCoCartesianEdge (globalAutomorphicFamily.proj χ₁ hχ₁)
        ((pullback.fst _ _ ≫ pullback.fst _ S₂ ≫ b).app _ e))
    (hbl : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap b hb s))
    {Q : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hQ : AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ₁ hχ₁)
      (globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι ≫ b)
      (Q ≫ globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι)) :
    ∃ (Ψ : plainPart (satakeFamily.proj hχ₂ S₂) ⟶ plainPart (satakeFamily.proj hχ₁ S₁))
      (hΨ : Ψ ≫ plainProj (satakeFamily.proj hχ₁ S₁) = plainProj (satakeFamily.proj hχ₂ S₂)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₂ S₂)) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ₁ S₁)) (Ψ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Ψ hΨ s)) ∧
      Ψ ≫ pullback.fst _ _ ≫ pullback.snd _ S₁ = pullback.fst _ _ ≫ pullback.snd _ S₂ ∧
      ∀ (i₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₂ S₂))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₂ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₂ =
          globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ (fibre _ _).ι)
        (i₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ₁ S₁))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)))
        (_ : i₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S₁ =
          globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁ ≫ (fibre _ _).ι),
        AreNaturallyEquivalent (i₂ ≫ InfinityCat.fibreMap Ψ hΨ _) (Q ≫ i₁) := by
  obtain ⟨hL₂, hG₂⟩ := leftFibrations_chains (X := X) h₂
  have hA₁ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₁ χ₁ hχ₁
  have hq := isCoCartesianFibration_automorphicFamily_of_global χ₁ hχ₁
    (leftFibrations_chains (X := X) h₁).1 hA₁
  have hA₂ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₂ χ₂ hχ₂
  have := (isCoCartesianFibration_satakeFamily hχ₂ hS₂ (hG₂ L₂ χ₂ hχ₂) hL₂ hA₂).1
  have := hA₁.1
  have hc : (pullback.fst (globalAutomorphicFamily.keepColours χ₂ hχ₂) S₂ ≫ b) ≫
      globalAutomorphicFamily.keepColours χ₁ hχ₁ = pullback.snd _ S₂ ≫ S₂ ≫ J := by
    rw [Category.assoc, hbJ, pullback.condition_assoc]
  have hp : (pullback.fst (globalAutomorphicFamily.keepColours χ₂ hχ₂) S₂ ≫ b) ≫
      globalAutomorphicFamily.proj χ₁ hχ₁ = satakeFamily.proj hχ₂ S₂ := by
    rw [Category.assoc, hb]
  refine exists_plainMap_of_colourMap h₁ h₂ hS₁ hS₂ hp
    (hc ▸ CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_symm hq hS)) hbV (fun s => ?_) fun j hj => ?_
  · refine Eq.mpr (congrArg _ ((cancel_mono (fibre (globalAutomorphicFamily.proj χ₁ hχ₁) s).ι).1
      ?_)) (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_satakeFamily h₂ hS₂ (hχ := hχ₂) s).2 (hbl s))
    exact (Subcomplex.lift_ι _ _).trans ((Category.assoc _ _ _).symm.trans
      ((Subcomplex.lift_ι _ _ =≫ b).symm.trans ((Category.assoc _ _ _).trans
        ((_ ≫= Subcomplex.lift_ι _ _).symm.trans (Category.assoc _ _ _).symm))))
  · have h := congrArg (· ≫ b) hj
    simp only [Category.assoc] at h ⊢
    exact h ▸ hQ

end SatakeTheory.MainEquivalence

end

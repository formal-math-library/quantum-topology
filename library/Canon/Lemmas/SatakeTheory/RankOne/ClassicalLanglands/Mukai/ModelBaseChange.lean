import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.DerivedBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# Flat base change for infinity-categories of quasi-coherent complexes

For a cartesian square of quasi-compact separated schemes with a flat base, right adjoints of the
inverse images along the vertical maps commute with the inverse images along the horizontal maps,
on all localisations of K-flat complexes at the quasi-isomorphisms.  Both composites are computed
on complexes of quasi-coherent modules by Čech resolutions, where they are related by the base
change map.

## Main results

* `AlgebraicGeometry.Scheme.Modules.areNaturallyEquivalent_toKFlat_comp_of_flat`: the inverse
  image along a flat morphism, on all complexes.
* `AlgebraicGeometry.Scheme.Modules.areNaturallyEquivalent_baseChange`: flat base change.
-/

universe u

open CategoryTheory Limits TopologicalSpace SSet InfinityCat CobordismGeneral.Localisation

noncomputable section

namespace SatakeTheory.RankOne

/-- A composite of functors acts on complexes as the composite of the actions. -/
theorem CategoryTheory.Functor.mapHomologicalComplex_comp {A B C ι : Type*} [Category* A]
    [Category* B] [Category* C] [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
    (F : A ⥤ B) (G : B ⥤ C) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [(F ⋙ G).PreservesZeroMorphisms] (c : ComplexShape ι) :
    (F ⋙ G).mapHomologicalComplex c = F.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c :=
  rfl

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.InfinityCat

/-- Two composites joined, after a resolution of the source, by maps in `W` agree after a map that
inverts `W`. -/
theorem areNaturallyEquivalent_of_resolution {A A' B B' : Type (u + 1)} [Category.{u} A]
    [Category.{u} A'] [Category.{u} B] [Category.{u} B'] {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve B' ⟶ D} {W : MorphismProperty B'} [W.RespectsIso]
    (hloc : ∀ e, nerveEdges W e → D.IsInvertibleEdge (loc.app _ e)) {C : A ⥤ A} {C' : A' ⥤ A'}
    {r : A ⥤ B} {l : B ⥤ B'} {l' : A ⥤ A'} {r' : A' ⥤ B'} {T T' : A ⥤ B'} (β : T ⟶ T')
    (hT : T = r ⋙ l) (hT' : T' = l' ⋙ r') (c : 𝟭 A ⟶ C) (c' : 𝟭 A' ⟶ C')
    (hβ : ∀ K, IsIso (β.app (C.obj K))) (h' : ∀ K, W (r'.map (c'.app (l'.obj (C.obj K)))))
    (h : ∀ K, W (r'.map (C'.map (l'.map (c.app K))))) :
    AreNaturallyEquivalent (nerveMap (C ⋙ r) ≫ nerveMap l ≫ loc)
      (nerveMap l' ≫ nerveMap (C' ⋙ r') ≫ loc) := by
  subst hT hT'
  let η : (C ⋙ r) ⋙ l ⟶ C ⋙ l' ⋙ C' ⋙ r' := Functor.whiskerLeft C
    (β ≫ Functor.whiskerLeft l' (Functor.whiskerRight c' r'))
  let η' : l' ⋙ C' ⋙ r' ⟶ C ⋙ l' ⋙ C' ⋙ r' := Functor.whiskerRight c (l' ⋙ C' ⋙ r')
  have h₁ := natEquiv_nerveMap_comp_of_app hloc η fun K ↦ by
    have := hβ K
    exact (MorphismProperty.cancel_left_of_respectsIso W (β.app (C.obj K)) _).2 (h' K)
  have h₂ := natEquiv_nerveMap_comp_of_app hloc η' h
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_trans h₁ (natEquiv_symm h₂))

/-- A composite of three functors and a functor, both mapped by `W` to a third, agree after a map
that inverts `W`. -/
theorem areNaturallyEquivalent_comp_of_cospan {A₀ A₁ A₂ A : Type (u + 1)} [Category.{u} A₀]
    [Category.{u} A₁] [Category.{u} A₂] [Category.{u} A] {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve A ⟶ D} {W : MorphismProperty A}
    (hloc : ∀ e, nerveEdges W e → D.IsInvertibleEdge (loc.app _ e)) {P : A₀ ⥤ A₁} {Q : A₁ ⥤ A₂}
    {S : A₂ ⥤ A} {F G : A₀ ⥤ A} (α : P ⋙ Q ⋙ S ⟶ G) (β : F ⟶ G) (hα : ∀ K, W (α.app K))
    (hβ : ∀ K, W (β.app K)) :
    AreNaturallyEquivalent (nerveMap P ≫ nerveMap Q ≫ nerveMap S ≫ loc) (nerveMap F ≫ loc) := by
  rw [← nerveMap_comp_assoc, ← nerveMap_comp_assoc]
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_trans
    (natEquiv_nerveMap_comp_of_app hloc α hα)
    (natEquiv_symm (natEquiv_nerveMap_comp_of_app hloc β hβ)))

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder
  ConditionallyCompletePartialOrderInf.toPartialOrder in
/-- Composites on complexes joined, after a resolution of the source, by quasi-isomorphisms agree
after a map that inverts quasi-isomorphisms. -/
theorem areNaturallyEquivalent_of_complexResolution {A A' B B' : Type (u + 1)} [Category.{u} A]
    [Category.{u} A'] [Category.{u} B] [Category.{u} B'] [HasZeroMorphisms A] [HasZeroMorphisms A']
    [HasZeroMorphisms B] [HasZeroMorphisms B'] [CategoryWithHomology B'] {F : A ⥤ B} {G : B ⥤ B'}
    {G' : A ⥤ A'} {F' : A' ⥤ B'} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F'.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms] [(F ⋙ G).PreservesZeroMorphisms]
    [(G' ⋙ F').PreservesZeroMorphisms] (β : F ⋙ G ⟶ G' ⋙ F')
    {C : CochainComplex A ℤ ⥤ CochainComplex A ℤ} {C' : CochainComplex A' ℤ ⥤ CochainComplex A' ℤ}
    (c : 𝟭 (CochainComplex A ℤ) ⟶ C) (c' : 𝟭 (CochainComplex A' ℤ) ⟶ C')
    (hβ : ∀ K, IsIso ((NatTrans.mapHomologicalComplex β (.up ℤ)).app (C.obj K)))
    (h' : ∀ K, QuasiIso ((F'.mapHomologicalComplex (.up ℤ)).map
      (c'.app ((G'.mapHomologicalComplex (.up ℤ)).obj (C.obj K)))))
    (h : ∀ K, QuasiIso ((F'.mapHomologicalComplex (.up ℤ)).map
      (C'.map ((G'.mapHomologicalComplex (.up ℤ)).map (c.app K)))))
    {D : SSet.{u + 1}} [Quasicategory D] {loc : nerve (CochainComplex B' ℤ) ⟶ D}
    (hloc : ∀ e, nerveEdges (HomologicalComplex.quasiIso B' (.up ℤ)) e →
      D.IsInvertibleEdge (loc.app _ e)) :
    AreNaturallyEquivalent
      (nerveMap (C ⋙ F.mapHomologicalComplex (.up ℤ)) ≫ nerveMap (G.mapHomologicalComplex (.up ℤ)) ≫
        loc)
      (nerveMap (G'.mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (C' ⋙ F'.mapHomologicalComplex (.up ℤ)) ≫ loc) :=
  areNaturallyEquivalent_of_resolution hloc (NatTrans.mapHomologicalComplex β (.up ℤ))
    (CategoryTheory.Functor.mapHomologicalComplex_comp _ _ _)
    (CategoryTheory.Functor.mapHomologicalComplex_comp _ _ _) c c' hβ h' h

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}}

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder
  ConditionallyCompletePartialOrderInf.toPartialOrder in
/-- Flat base change on Čech resolutions for a cover of the source that is affine over the base,
after a map that inverts quasi-isomorphisms. -/
theorem areNaturallyEquivalent_cechFunctor_baseChange {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (H : IsPullback f' g' g f) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f'] [QuasiCompact g'] [QuasiSeparated g'] [Flat g'] {ι : Type} [LinearOrder ι]
    [Fintype ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
    [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι] (hU : ⨆ i, U i = ⊤)
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (hUf' : ∀ s : Finset ι, s.Nonempty → ∀ W : Y'.Opens, IsAffineOpen W →
      IsAffineOpen ((s.inf fun i ↦ g' ⁻¹ᵁ U i) ⊓ f' ⁻¹ᵁ W))
    {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (CochainComplex (qcProp Y').FullSubcategory ℤ) ⟶ D}
    (hloc : ∀ e, nerveEdges (HomologicalComplex.quasiIso (qcProp Y').FullSubcategory (.up ℤ)) e →
      D.IsInvertibleEdge (loc.app _ e)) :
    AreNaturallyEquivalent
      (nerveMap (cechFunctor U ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap ((qcPullback g).mapHomologicalComplex (.up ℤ)) ≫ loc)
      (nerveMap ((qcPullback g').mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (cechFunctor (fun i ↦ g' ⁻¹ᵁ U i) ⋙
          (qcPushforward f').mapHomologicalComplex (.up ℤ)) ≫ loc) := by
  have := preservesHomology_qcPullback g'
  refine InfinityCat.areNaturallyEquivalent_of_complexResolution
    (qcBaseChangeMap f g f' g' H.w.symm) (cechUnit U) (cechUnit fun i ↦ g' ⁻¹ᵁ U i)
    (isIso_qcBaseChangeMap_cechFunctor U H hUi hUf)
    (quasiIso_map_cechUnit_pullback_cechFunctor (f' := f') (g' := g') U hUi) (fun K ↦ ?_) hloc
  have := quasiIso_cechUnit_app U hU K
  exact quasiIso_map_cechFunctor_pushforward f' (fun i ↦ g' ⁻¹ᵁ U i) hUf'
    (((qcPullback g').mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app K))

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

section Flat

variable [X.IsSeparated] [Y.IsSeparated] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [Flat f]
  {ι κ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i))
  {V : κ → Y.Opens} (hV : ∀ i, IsAffineOpen (V i))

/-- Along a flat morphism, a map that restricts to the inverse image of K-flat complexes restricts
to the inverse image of all complexes of quasi-coherent modules. -/
theorem areNaturallyEquivalent_toKFlat_comp_of_flat (hUcov : ⨆ i, U i = ⊤)
    (hVcov : ⨆ i, V i = ⊤) {DX DY : SSet.QCat.{u + 1}}
    {locX : nerveQCat (isKFlatQuasicoherent X).FullSubcategory ⟶ DX}
    {locY : nerveQCat (isKFlatQuasicoherent Y).FullSubcategory ⟶ DY}
    (hlocX : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) locX.hom) {L : DY ⟶ DX}
    (hL : AreNaturallyEquivalent (locY.hom ≫ L.hom) (nerveMap (kFlatPullback f) ≫ locX.hom)) :
    AreNaturallyEquivalent ((nerveMap (toKFlat hV) ≫ locY.hom) ≫ L.hom)
      (nerveMap ((qcPullback f).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (toKFlat hU) ≫ locX.hom) := by
  have := DX.property
  have := DY.property
  have := (nerveQCat (CochainComplex (qcProp X).FullSubcategory ℤ)).property
  have := (nerveQCat (CochainComplex (qcProp Y).FullSubcategory ℤ)).property
  have := (nerveQCat (isKFlatQuasicoherent X).FullSubcategory).property
  have := (nerveQCat (isKFlatQuasicoherent Y).FullSubcategory).property
  let lf := (qcPullback f).mapHomologicalComplex (.up ℤ)
  have hiX := isLocalizationAt_nerveMap_toKFlat hU hUcov hlocX
  have := preservesHomology_qcPullback f
  have a₁ := hL.comp_left (nerveMap (toKFlat hV))
  have a₂ := ((kFlat_roundTrip hU hUcov hlocX).comp_left (nerveMap (kFlatPullback f))).comp_left
    (nerveMap (toKFlat hV))
  rw [Category.assoc]
  refine a₁.trans (a₂.trans (InfinityCat.areNaturallyEquivalent_comp_of_cospan hiX.1
    (Functor.whiskerRight (kFlatReplacementToSections hV) lf)
    (Functor.whiskerRight (toSectionsReplacement hV) lf) (fun K ↦ ?_) fun K ↦ ?_))
  · have := quasiIso_kFlatReplacementToSections hV K
    exact (inferInstance : QuasiIso (lf.map ((kFlatReplacementToSections hV).app K)))
  · have := quasiIso_toSectionsReplacement hV hVcov K
    exact (inferInstance : QuasiIso (lf.map ((toSectionsReplacement hV).app K)))

end Flat

/-- **Flat base change**: in a cartesian square of quasi-compact separated schemes with flat `g`,
any right adjoints of the inverse images along `f` and `f'` commute with the inverse images along
`g` and `g'`. -/
theorem areNaturallyEquivalent_baseChange [X.IsSeparated] [Y.IsSeparated] [X'.IsSeparated]
    [Y'.IsSeparated] [CompactSpace X] [CompactSpace Y] [CompactSpace X'] [CompactSpace Y']
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (H : IsPullback f' g' g f) [Flat g]
    {DX DY DX' DY' : SSet.QCat.{u + 1}}
    {locX : nerveQCat (isKFlatQuasicoherent X).FullSubcategory ⟶ DX}
    {locY : nerveQCat (isKFlatQuasicoherent Y).FullSubcategory ⟶ DY}
    {locX' : nerveQCat (isKFlatQuasicoherent X').FullSubcategory ⟶ DX'}
    {locY' : nerveQCat (isKFlatQuasicoherent Y').FullSubcategory ⟶ DY'}
    (hlocX : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) locX.hom)
    (hlocY : IsLocalizationAt (nerveEdges (kFlatQuasiIso Y)) locY.hom)
    (hlocX' : IsLocalizationAt (nerveEdges (kFlatQuasiIso X')) locX'.hom)
    (hlocY' : IsLocalizationAt (nerveEdges (kFlatQuasiIso Y')) locY'.hom)
    {Lf : DY ⟶ DX} {Rf : DX ⟶ DY} {Lf' : DY' ⟶ DX'} {Rf' : DX' ⟶ DY'} {Lg : DY ⟶ DY'}
    {Lg' : DX ⟶ DX'}
    (hf : AreNaturallyEquivalent (locY.hom ≫ Lf.hom) (nerveMap (kFlatPullback f) ≫ locX.hom))
    (hf' : AreNaturallyEquivalent (locY'.hom ≫ Lf'.hom)
      (nerveMap (kFlatPullback f') ≫ locX'.hom))
    (hg : AreNaturallyEquivalent (locY.hom ≫ Lg.hom) (nerveMap (kFlatPullback g) ≫ locY'.hom))
    (hg' : AreNaturallyEquivalent (locX.hom ≫ Lg'.hom)
      (nerveMap (kFlatPullback g') ≫ locX'.hom))
    (adjf : InfinityCat.Adjunction Lf Rf) (adjf' : InfinityCat.Adjunction Lf' Rf') :
    AreNaturallyEquivalent (Rf.hom ≫ Lg.hom) (Lg'.hom ≫ Rf'.hom) := by
  have := DX.property
  have := DY.property
  have := DX'.property
  have := DY'.property
  have : Flat g' := MorphismProperty.of_isPullback H ‹Flat g›
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y
  obtain ⟨nX', UX', hUX', hUX'c⟩ := exists_finite_affine_cover X'
  obtain ⟨nY', UY', hUY', hUY'c⟩ := exists_finite_affine_cover Y'
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  let hX' (i : ULift.{u} (Fin nX')) : IsAffineOpen (UX' i.down) := hUX' i.down
  let hY' (i : ULift.{u} (Fin nY')) : IsAffineOpen (UY' i.down) := hUY' i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUYc
  have hX'c : ⨆ i : ULift.{u} (Fin nX'), UX' i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUX'c
  have hY'c : ⨆ i : ULift.{u} (Fin nY'), UY' i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hUY'c
  let U' : Fin nX → X'.Opens := fun i ↦ g' ⁻¹ᵁ UX i
  have hqc := quasiCompact_finsetInf_ι UX hUX
  have hqc' : ∀ s : Finset (Fin nX), QuasiCompact (s.inf U').ι :=
    fun s ↦ quasiCompact_finsetInf_preimage_ι UX g' s
  have hUf := isAffineOpen_finsetInf_inf_preimage UX f hUX
  have hUi (s : Finset (Fin nX)) (hs : s.Nonempty) : IsAffineHom (s.inf UX).ι := by
    have : IsAffine (s.inf UX : X.Opens) := isAffineOpen_finsetInf hUX hs
    have : IsAffineHom ((s.inf UX).ι ≫ terminal.from X) := by
      rw [terminal.hom_ext ((s.inf UX).ι ≫ terminal.from X)
        (terminal.from (s.inf UX : X.Opens).toScheme)]
      infer_instance
    exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) _
      (terminal.from X) inferInstance inferInstance
  have hU'f := isAffineOpen_finsetInf_preimage_inf H UX hUf
  have hU'c : ⨆ i, U' i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hUXc]; rfl
  obtain ⟨L₀, R₀, hL₀, hR₀, ⟨adj₀⟩⟩ :=
    exists_derivedAdjunction hX hY hYc hXc f UX hUf hUXc hlocX hlocY
  obtain ⟨L₀', R₀', hL₀', hR₀', ⟨adj₀'⟩⟩ :=
    exists_derivedAdjunction hX' hY' hY'c hX'c f' U' hU'f hU'c hlocX' hlocY'
  have eR : AreNaturallyEquivalent Rf.hom R₀.hom :=
    adjf.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp hlocY DX.property
        (natEquiv_of_areNaturallyEquivalent (hf.trans hL₀.symm))))
  have eR' : AreNaturallyEquivalent Rf'.hom R₀'.hom :=
    adjf'.areNaturallyEquivalent_right adj₀' (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp hlocY' DX'.property
        (natEquiv_of_areNaturallyEquivalent (hf'.trans hL₀'.symm))))
  have hiX := isLocalizationAt_nerveMap_toKFlat hX hXc hlocX
  have hiY' := isLocalizationAt_nerveMap_toKFlat hY' hY'c hlocY'
  refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hiX DY'.property
    (natEquiv_of_areNaturallyEquivalent ?_))
  have a₁ := areNaturallyEquivalent_toKFlat_comp_of_flat g hY' hY hY'c hYc hlocY' hg
  have a₂ := areNaturallyEquivalent_toKFlat_comp_of_flat g' hX' hX hX'c hXc hlocX' hg'
  have b₁ := ((eR.comp_left (nerveMap (toKFlat hX) ≫ locX.hom)).trans hR₀).comp_right Lg.hom
  have b₂ := ((eR'.comp_left (nerveMap (toKFlat hX') ≫ locX'.hom)).trans hR₀').comp_left
    (nerveMap ((qcPullback g').mapHomologicalComplex (.up ℤ)))
  have a₂' := a₂.comp_right Rf'.hom
  simp only [Category.assoc] at a₁ a₂' b₁ b₂ ⊢
  exact (b₁.trans (a₁.comp_left _)).trans ((areNaturallyEquivalent_cechFunctor_baseChange H UX hUXc
    hUi hUf hU'f hiY'.1).trans (a₂'.trans b₂).symm)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

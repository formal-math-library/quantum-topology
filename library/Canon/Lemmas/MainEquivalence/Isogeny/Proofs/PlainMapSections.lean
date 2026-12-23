import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PlainMapColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge

/-!
# Sections of colours under a map of families, for a Satake map of another group

Let `c` be a functor from half-twisted crystals to sheaves on the local systems of a group, given by
a map of families over the sources of a Satake map, which may be one of another group.  If global
sections after `c` are what a compact half-twisted crystal `A` corepresents, then `c` carries the
sections of colours at `A` to those at the structure sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.keeps_satakeFamily_of_hasUnitValues`: universal colours.
* `SatakeTheory.CoarseFunctor.equivalent_map_of_plainMap`: the maps to sections of colours.
* `SatakeTheory.CoarseFunctor.equivalent_sections_of_plainMap`: the sections of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

attribute [local instance] quasicategory_fibre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : UnitAssociative.HasUnitValues P S)
  (hI : IsIdentityOnTuples S)
  {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
  (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
    (Ψ ≫ (halfTwisted L).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
  (hR : IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hje : InfinityCat.IsEquivalence j)
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  (hO : sheafClass O = 1)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hΦc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
  (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
  (hV : HasRestrictionValues (fromTupleSheaves X BG) YB.toColourEmbedding)

include hG hGd hη hS hI hA hi

omit [Algebra.FiniteType k Hd] in
/-- **The universal colours of the family over the sources of a Satake map** keep coCartesian edges
along cartesian arrows, also if the Satake map belongs to another group. -/
theorem keeps_satakeFamily_of_hasUnitValues (hLS : (localSystems X BG).IsPerfectArtinStack)
    {T T' : LabelledOperator.{u + 1}} (f : T ⟶ T')
    (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : YA.Keeps f := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hC := hG' L χ hχ
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 hC hL hF
  have hcc := isCoCartesianEdge_satakeFamily_colours hχ hS.1 hC hL hF
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s) {O} (hO : sheafClass O = 1) N :=
    isAction_of_hasUnitValues hC hL hG hS hF e N hO
  refine YA.isCoCartesianEdge_adjoint_of_actOn (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS.1))
    (isCoCartesianEdge_plainPart_colours hQ hcc)
    (fun f hact hlabel => exists_value_satakeFamily hχ hS.1 hC hL hF f hact hlabel
      (plainPart_colours (satakeFamily_colours_proj hχ hS.1)))
    (exists_isEquivalence_lift_representations X BG) (fun m => ?_)
    (exists_edge_actOn_satakeFamily hS.1 hC hL hF hone) f hf
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.1.choose (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
      (isEquivalence_crystalsToFibre hC (m + 1))
  have := hD.1
  have := hD.2.1
  exact keeps_actOn hη hGd hLS hQ hcc (fun f hf hact hlabel => identifiesFibre_satakeFamily hχ hS.1
      hC hL hF (identifiesFibre_forgetting hχ hC hL hF f hf hact hlabel)) hD
    (fun hg hb => ModuleFibre.preservesColimitsInEachVariable_satakeFamily hG hS.1 hC
      hD.preservesSmallColimits hg hb)
    (preservesSmallColimits_adjoint_satakeFamily hG hGd hη hLS hS.1 hI hi hA YA hone rfl)
    (fun hten ht _ hP _ hO => isEquivalence_act_satakeFamily hG hS.1 hC hten hP ht
      (fun hg => carries_colourAction_of_isPair hS.1 hC hL hF hone
        (sheafClass_structureSheaf _) hg) (hO ▸ isUnit_one))
    (generatesUnderColimits_twistedExteriorCrystals hG L (Labels.{u} m))
    (fun hq hten hten' ht _ hP _ hJ _ hM => exists_keptValue_satakeFamily hG hGd hη hLS hS.1 hI
      (isUnitalAt_satakeFamily_of_hasUnitValues hG hη hS) hi hA YA hq
      (isCoCartesianFibration_representationFamily X BG) _ hten hten' ht hP hJ hC
      (isEquivalence_of_relabelled (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hD hM)
      ((congrArg (· ≫ pullback.fst _ S) hM).trans ((Category.assoc _ _ _).trans
        (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ _) hD')))))

include hje hj hO hcc hcolim hΦc hV

/-- **The maps to sections of colours agree** on modules without labels, for a map of families whose
value at the one vacuum object is corepresented by the structure sheaf. -/
theorem equivalent_map_of_plainMap
    (u : Edge (j.app _ O) ((InfinityCat.fibreMap Φ hΦ _).app _ (i.app _ A)))
    (hu : ∀ y : (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (i.app _ A) ⟶ HomotopyCategory.mk y =>
        HomotopyCategory.homMk u.toTruncated ≫ (mapHo (InfinityCat.fibreMap Φ hΦ _)).map g) :
    AreNaturallyEquivalentOver (SectionFamily.proj _ _)
      ((fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ YA.map)
      ((fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ Φ ≫ YB.map) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hQ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hr := isCoCartesianFibration_representationFamily X BG
  have hQA := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hQ
  have hQB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQA
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hQB
  have hcol₁ := plainPart_colours (satakeFamily_colours_proj hχ hS.1)
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  have hR := exists_isEquivalence_lift_representations X BG
  have hid₁ {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hf : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hf' : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hQ f hf hf' hcol₁
  have hid₂ {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n)
      (hf : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (hf' : Function.Bijective (HeckeActionOperad.Hom.label f)) :=
    exists_value_spectralFamily X BG f hf hf' hcol₂
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap colours.{u + 1})) := (hr.of_isPullback (.of_hasPullback _ _)).1
  have : InnerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap relabel.{u + 1})) := (hq₁.of_isPullback (.of_hasPullback _ _)).1
  have : InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap relabel.{u + 1})) := (hq₂.of_isPullback (.of_hasPullback _ _)).1
  obtain ⟨θ, θ₀, θ₁, hθ, hθc, hθu⟩ := exists_universalTransformation_of_isUnitalAt hG hS.1 hI
    (isUnitalAt_satakeFamily_of_hasUnitValues hG hη hS)
    (isEquivalence_of_fromBunSheaves hi hG hS.1.choose) hi hLS hje hj hO YA YB hΦ hcc hΦc u hu
  obtain ⟨T, T₀, T₁, hT, hk, hTu⟩ := exists_mate_isUniversalAt hΦ θ₀ θ₁ hθ
    (YA.isInvertibleTransformation_counit hq₁ hr hcol₁ hid₁ hR)
    (YB.isInvertibleTransformation_counit hq₂ hr hcol₂ hid₂ hR) hΦc.areNaturallyEquivalent hθc
  have hKA {S₁ S₂ : LabelledOperator.{u + 1}} (f : S₁ ⟶ S₂)
      (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : YA.Keeps f :=
    keeps_satakeFamily_of_hasUnitValues hG hGd hη hS hI hA hi YA hLS f hf
  have hKB {S₁ S₂ : LabelledOperator.{u + 1}} (f : S₁ ⟶ S₂)
      (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : YB.Keeps f :=
    keeps_spectralFamily hη hGd hLS hV f hf
  refine equivalent_map_of_isIso_mateAt hΦ T₀ T₁ hT hr hq₂ hcc _ fun z' z S' x hz hx => ?_
  obtain ⟨hS', h₀⟩ := index_restrict YA.toColourEmbedding hx hz
  obtain ⟨o, m, l⟩ := S'
  obtain rfl : o = PlainOperator.moduleObject 0 := h₀
  obtain ⟨J, -, hJ⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  obtain ⟨x', hx', x'', hx''⟩ := exists_carries_restrict YA.toColourEmbedding hS' hz
  refine (isIso_mateAt_iff_of_labelled hΦ T₀ T₁ hT hr hq₁ hcc (fun S => hKA S.toLabelled
    inferInstance) (fun S => hKB S.toLabelled inferInstance)
      ((congrArg ((pullback.fst _ (nerveMap relabel)).app _) hx).trans hx')).2 ?_
  refine isIso_mateAt_of_crystals hGd hη hLS hΦ T₀ T₁ hT hq₁ hcol₁
    (isCoCartesianEdge_plainPart_colours hQA (isCoCartesianEdge_satakeFamily_colours hχ hS.1
      (hglobal L χ hχ) hlocal hQ)) hid₁ hcc hk hKA hKB
    (generatesUnderColimits_plainPart hS.1 hI (hglobal L χ hχ) hlocal hQ
      (generatesUnderColimits_twistedExteriorCrystals hG L _))
    (preservesSmallColimits_adjoint_satakeFamily hG hGd hη hLS hS.1 hI hi hA YA
      (fun e _ hO N => isAction_of_hasUnitValues (hglobal L χ hχ) hlocal hG hS hQ e N hO)
      (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (n := m + 1) rfl)
    (preservesSmallColimits_adjoint_spectralFamily YB.toColourEmbedding hη hLS
      (fun l _ hE => hV.exists_values (isEquivalence_fromTupleSheaves X BG) l hE)
      (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (s := m + 1) rfl) (hcolim _) hJ
      (fun _ => Iff.rfl) ?_ x' ?_
  · rintro x ⟨y, x', hx', hx⟩ N
    exact (hTu _ x).1 (hθu hJ N hx' hx)
  · exact ⟨_, x'', hx''⟩

include hΨ hΨc hR hF

/-- **A map to the spectral family carries the sections of colours** at a compact object to those at
the structure sheaf, if global sections after it are what this object corepresents.  The Satake map
may belong to another group than the local systems. -/
theorem equivalent_sections_of_plainMap :
    AreNaturallyEquivalent (i ≫ fibreMap YA.map YA.map_proj _)
      (c ≫ j ≫ fibreMap YB.map YB.map_proj _) := by
  obtain ⟨u, hu⟩ := exists_corepresentingEdge hΨ hΨc hR hO
    (isEquivalence_of_fromBunSheaves hi hG hS.1.choose) hje hF
  have h := equivalent_map_of_plainMap hG hGd hη hS hI hA hi hje hj hO hΦ hcc hcolim hΦc
    YA YB hV u hu
  have h' : AreNaturallyEquivalent (fibreMap YA.map YA.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject 0)))
      (InfinityCat.fibreMap Φ hΦ _ ≫ fibreMap YB.map YB.map_proj _) := by
    have h₁ : fibreMap YA.map YA.map_proj (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ YA.map := Subcomplex.lift_ι _ _
    have h₂ : fibreMap YB.map YB.map_proj (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ YB.map := Subcomplex.lift_ι _ _
    have h₃ : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
    have := h.innerFibration
    obtain ⟨T, T₀, T₁, hT, hTi⟩ := h.exists_invertibleTransformation
    exact areNaturallyEquivalent_fibre T (T₀.trans h₁.symm)
      (T₁.trans (by rw [Category.assoc, h₂, reassoc_of% h₃])) (hT.trans ((congrArg (fst _ _ ≫ ·)
        (fibre_ι_comp (plainProj (satakeFamily.proj hχ S)) _)).trans (comp_const _ _))) hTi
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X BG)
    (PlainOperator.moduleObject 0)
  have h₄ := hF.comp_right (fibreMap YB.map YB.map_proj _)
  rw [Category.assoc, Category.assoc] at h₄
  exact (h'.comp_left i).trans h₄

end SatakeTheory.CoarseFunctor

end

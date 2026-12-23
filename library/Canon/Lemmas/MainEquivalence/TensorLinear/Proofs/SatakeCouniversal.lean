import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LabelledIntegrals

/-!
# Maps of families of modules that keep colours keep couniversal arrows

A map from the family over the sources of a Satake map to the spectral family, on the parts without
scalars, gives functors with labels if it keeps colours and colimits.  These commute with integrals
over the labels, so the map keeps couniversal arrows.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.keepsCouniversalArrows_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Maps of families that keep colours** commute with integrals over labels. -/
theorem keepsCouniversalArrows_satakeFamily (hG : HopfAlgebra.IsReductive k H)
    (hS : IsSatakeMap P Pd η S) (hη : IsClassifyingStack k Hd η)
    (hLS : IsPerfectArtinStack (localSystems X BG))
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)) : KeepsCouniversalArrows hΦ := by
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  replace hC := hC L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 hC hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hB' : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  intro m p₁ p₂ hp₁ hp₂ α R Y κ hκ N
  let D := labelledCrystals (hχ := hχ) hS.1 hC
  have hD := isEquivalence_labelledCrystals (hχ := hχ) hS.1 hC
  let D₀ := halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ D 0
  have hD₀ : IsEquivalence D₀ := (isEquivalence_halfTwistedFst hC).comp (hD 0)
  let t n := fromTupleSheaves X BG n ≫ (plainFibreIso _ (PlainOperator.moduleObject n)).inv
  have ht n : IsEquivalence (t n) := by
    have hE := isEquivalence_fromTupleSheaves X BG n
    have : Quasicategory (fibre (spectralFamily.proj X BG)
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n).operator) : SSet) := hE.2.1
    have := (plainFibreIso (spectralFamily.proj X BG) (PlainOperator.moduleObject n)).isIso_inv
    exact hE.comp (isEquivalence_of_isIso
      (plainFibreIso (spectralFamily.proj X BG) (PlainOperator.moduleObject n)).inv)
  let j := underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ t 0
  have hj : IsEquivalence j :=
    ((isEquivalence_fromTupleSheaves X BG 0).of_comp_right (fromSheaves_eq X BG ▸
      LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG)).comp (ht 0)
  have eqv {K C D : SSet.{u + 1}} [Quasicategory K] {E : C ⟶ D} (hE : IsEquivalence E)
      (f : K ⟶ D) : ∃ g : K ⟶ C, AreNaturallyEquivalent (g ≫ E) f ∧
        (SSet.PreservesSmallColimits.{u} f → SSet.PreservesSmallColimits.{u} g) := by
    obtain ⟨_, _, G, h, h'⟩ := id hE
    have hG : IsEquivalence G := ⟨‹_›, ‹_›, _, h'.symm, h.symm⟩
    exact ⟨f ≫ G, (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm
      (Category.comp_id f)).mp (h'.comp_left f), fun hf =>
        PresentableObj.preservesSmallColimits_comp hf hG.preservesSmallColimits⟩
  have := hD₀.1
  have := (hD (m + 1)).1
  have := (hD (m + 1)).2.1
  have := (ht (m + 1)).1
  have := (ht (m + 1)).2.1
  have := hj.1
  have := hj.2.1
  obtain ⟨c, hc, -⟩ := eqv hj (D₀ ≫ InfinityCat.fibreMap Φ hΦ _)
  obtain ⟨c₁, hc₁, hc₁'⟩ := eqv (ht (m + 1)) (D (m + 1) ≫ InfinityCat.fibreMap Φ hΦ _)
  have hP := areNaturallyEquivalent_halfTwistedFst hS.1 hC hL hA hp₁
  have hp : AreNaturallyEquivalent (p₁ ≫ InfinityCat.fibreMap Φ hΦ _)
      (InfinityCat.fibreMap Φ hΦ _ ≫ p₂) :=
    (hp₁.map hΦ hcc).unique hB' ((congrArg₂ (Carries _ _) ((Category.comp_id _).trans
      (Category.id_comp _).symm) rfl).mp (hp₂.precomp (InfinityCat.fibreMap Φ hΦ _)))
  have hj₂ : AreNaturallyEquivalent (underlyingPullback (forgetTuple X BG (Labels.{u} m)) ≫
      t (m + 1)) (j ≫ p₂) := by
    let f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject (m + 1) :=
      relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0
    have h₁ : Carries (spectralFamily.proj X BG) (PlainOperator.toHecke.map f)
        (fromTupleSheaves X BG 0) _ := Tori.carries_fromTupleSheaves X BG _
    have h₂ := (h₁.comp_plainFibreIso_inv hB).unique hB'
      ((congrArg (Carries _ f · _) (Category.comp_id _)).mp (hp₂.precomp (t 0)))
    refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _).symm).mp
      (h₂.comp_left (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0)))))
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ t (m + 1)) ((Prestack.underlyingPullback_comp _ _).symm.trans
        (congrArg underlyingPullback (tupleChange_forgetTuple X BG _)))))
  have left {K A B B' C : SSet.{u + 1}} {x : K ⟶ A} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
      {g' : B' ⟶ C} (h : AreNaturallyEquivalent (f ≫ g) (f' ≫ g')) :
      AreNaturallyEquivalent ((x ≫ f) ≫ g) ((x ≫ f') ≫ g') :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).mp
      (h.comp_left x)
  have hl : IsLabelledFunctor hS.1 hC c c₁ := by
    refine ⟨?_, ?_, fun {_ hq T} hT {K V N N'} h => ?_⟩
    · exact hc₁' (PresentableObj.preservesSmallColimits_comp (hD (m + 1)).preservesSmallColimits
        (hcolim _))
    · refine (ht (m + 1)).cancel_right ?_
      exact (left hc₁).trans ((hP.comp_right _).trans ((left hp).trans
        ((hc.comp_right p₂).symm.trans (left hj₂).symm)))
    · refine areNaturallyEquivalent_tensor_of_isAction hS.1 hC hL hA hΦ hcc hcol
        (D := D (m + 1) ≫ (plainFibreIso _ _).hom) ?_ hT ?_
      · have h₁ := hc₁.comp_right
          (plainFibreIso (spectralFamily.proj X BG) (PlainOperator.moduleObject (m + 1))).hom
        refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h₁
        · exact (Category.assoc _ _ _).trans (congrArg (c₁ ≫ ·) ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))
        · exact (Category.assoc _ _ _).trans ((congrArg (D (m + 1) ≫ ·)
            (plainFibreIso_hom_comp hΦ _).symm).trans (Category.assoc _ _ _).symm)
      · have e := (Category.assoc _ _ _).trans
          (labelledCrystals_plainForget (hχ := hχ) hS.1 hC (m + 1))
        exact (congrArg (fun a => IsAction χ hχ id _ (N ≫ a) (N' ≫ a)) e).mpr h
  have sq {A B C D : SSet.{u + 1}} [Quasicategory A] [Quasicategory D] {f : A ⟶ B} {g : B ⟶ D}
      {f' : A ⟶ C} {g' : C ⟶ D} (h : AreNaturallyEquivalent (f ≫ g) (f' ≫ g')) :
      Nonempty (mapHo f ⋙ mapHo g ≅ mapHo f' ⋙ mapHo g') := by
    rw [← mapHo_comp, ← mapHo_comp]
    exact h.nonempty_iso_hoFunctor
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hL hA)
  obtain ⟨sP⟩ := sq hP
  obtain ⟨sκ⟩ := sq hc₁
  obtain ⟨s⟩ := sq hc
  obtain ⟨sa⟩ := sq hj₂
  have : (mapHo D₀).IsEquivalence := isEquivalence_hoFunctor_map hD₀
  have : (mapHo (D (m + 1))).IsEquivalence := isEquivalence_hoFunctor_map (hD _)
  have : (mapHo j).IsEquivalence := isEquivalence_hoFunctor_map hj
  have : (mapHo (t (m + 1))).IsEquivalence := isEquivalence_hoFunctor_map (ht _)
  exact bijective_of_couniversalSquares sP sκ s sa
    (fun i _ _ _ hθ => hl.keepsCouniversal hS.2.1 hU hG hLS i _ hθ) α hκ N

end SatakeTheory.CoarseFunctor

import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitAdjointColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Compact values of colours

The value of a colour on a compact half-twisted crystal is compact, if the colour is the tensor
product of a coherent sheaf on the tuples of points with dualisable sheaves at the labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourValue.isCardinalCompact_crystal`: colours from the curve.
* `SatakeTheory.CoarseFunctor.IsColourValue.isCardinalCompact_of_dualisable`: dualisable sheaves.
* `SatakeTheory.CoarseFunctor.isCardinalCompact_of_isUniversalArrowTo`: integrals along the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

include hS hG in
/-- Half-twisted crystals as modules without labels over the sources of a Satake map. -/
theorem exists_bunModules :
    ∃ i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι := by
  obtain ⟨D, -, hD⟩ := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.choose (Y := HeckeActionOperad.moduleObject.{u + 1} 0) rfl)
      (isEquivalence_crystalsToFibre hG 0)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  refine ⟨halfTwistedFst L _ ≫ D ≫ e.inv, ?_⟩
  rw [← halfTwistedFst_crystalsToFibre hG, ← hD]
  simp only [Category.assoc]
  rw [← reassoc_of% he, e.inv_hom_id_assoc]
  exact congrArg (halfTwistedFst L _ ≫ D ≫ ·) (forgetSource_ι _).symm

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))

include hL hA hb hi in
/-- **Values of colours on one crystal** are the orbit of the crystal. -/
theorem IsColourValue.exists_orbit {s : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι) :
    ∃ E : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
        (nerveMap LabelledOperator.relabel.{u + 1}))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) : SSet.{u + 1}) ⟶
        fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))),
      IsEquivalence E ∧ E ≫ (fibre _ _).ι =
        (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S ∧
      AreNaturallyEquivalent ((V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ E)
        ((lift (𝟙 _) (SSet.const A) ≫ b) ≫ crystalsToFibre hG (m + 1)) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hp : IsCoCartesianFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1})) :=
      .of_isPullback (.of_hasPullback _ _) (.of_isPullback (.of_hasPullback _ _) hQ)
  have := hp.1
  have := hA.1
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl
  have := quasicategory_fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1}))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (m + 1)))
  -- the object acted on
  obtain ⟨e₀, he₀, hie⟩ := exists_moduleIso hG hi
  have hy : (e₀.hom.app _ (i.app _ A)).1 =
      (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ (i.app _ A).1 :=
    congrArg (fun f : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶ _ =>
        f.app _ (i.app _ A)) he₀
  let K : SSet.{u + 1} := QCoh (spreadPrestack X BG (Labels.{u} m))
  have hM : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      ((SSet.const (e₀.hom.app _ (i.app _ A)) : K ⟶ _) ≫ forgetSource hχ S _)
        ((SSet.const A : K ⟶ _) ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) := by
    have h := (carries_halfTwistedFst hG hA (n := m + 1) (relabelModule _ Fin.elim0)).precomp
      (SSet.const A : K ⟶ _)
    refine (congrArg (Carries _ _ · _) ((congrArg (_ ≫ ·) hie.symm).trans ?_)).mp h
    exact congrArg (· ≫ forgetSource hχ S _) (SSet.const_comp A (i ≫ e₀.hom))
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have h₁ := isAction_orbit hS hG hL hA Y hy hV (a := (V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ e.hom)
    (by simp only [Category.assoc, he, InfinityCat.fibreMap, Subcomplex.lift_ι_assoc]) hM
  have h₂ := hb.precomp (lift (𝟙 _) (SSet.const A))
  simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp] at h₂
  refine ⟨e.hom ≫ forgetSource hχ S _, isEquivalence_of_isIso _, ?_, ?_⟩
  · rw [Category.assoc, forgetSource_ι, reassoc_of% he]
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _)
    (Category.assoc _ _ _).symm).mp (h₁.unique hG hL hA h₂)

include hL hA hb hi in
/-- The value of a colour is compact when its value in the orbit is. -/
theorem IsColourValue.isCardinalCompact_iff {s : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    (Z : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (b.app _ (Z, A)) ↔
      SSet.IsCardinalCompact.{u} Cardinal.aleph0
        ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z) := by
  obtain ⟨E, hE, -, h⟩ := hb.exists_orbit hL hA hi Y hV
  have hD := isEquivalence_crystalsToFibre (hχ := hχ) hG (m + 1)
  have := hE.1
  have := hE.2.1
  have := hD.2.1
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h Z
  have e : (lift (𝟙 _) (SSet.const A) ≫ b).app _ Z = b.app _ (Z, A) :=
    congrArg (fun z => b.app _ (Z, z)) (const_app_zero A Z)
  have i' : hoObj (E.app _ ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z)) ≅
      hoObj ((crystalsToFibre hG (m + 1)).app _ (b.app _ (Z, A))) :=
    i ≪≫ eqToIso (congrArg (fun z => hoObj ((crystalsToFibre hG (m + 1)).app _ z)) e)
  refine (hD.isCardinalCompact_iff Cardinal.aleph0 (b.app _ (Z, A))).symm.trans
    (Iff.trans ⟨isCardinalCompact_of_retract ⟨i'.hom, i'.inv, i'.hom_inv_id⟩,
      isCardinalCompact_of_retract ⟨i'.inv, i'.hom, i'.inv_hom_id⟩⟩
        (hE.isCardinalCompact_iff Cardinal.aleph0 _))

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : HopfAlgebra.IsReductive k Hd)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b)
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

include hH hHd hη hb hone

/-- **Dualisable colours keep compact values**, if structure sheaves with one label act
trivially. -/
theorem IsColourValue.isCardinalCompact_of_dualisable (j : Labels.{u} m) {U : sheafColours BG}
    (hU : ∃ A, Nonempty (ExactPairing U A))
    {Z Z' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass Z' = sheafClass Z * pullbackClass (Tori.entryValue X BG j) (toSkeleton U))
    (hZ : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (b.app _ (Z, A))) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (b.app _ (Z', A)) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨i, hi⟩ := exists_bunModules (hS := hS) (hG := hG)
  obtain ⟨Y⟩ := nonempty_orbitEmbedding_satakeFamily hH hχ hHd hη hS (i.app _ A)
  obtain ⟨V₀, -, hV₀⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  rw [hb.isCardinalCompact_iff hL hF hi Y hV₀] at hZ ⊢
  exact isCardinalCompact_orbit_of_dualisable hH hS hG (fun hg =>
    carries_colourAction_of_isPair hS hG hL hF hone (sheafClass_structureSheaf _) hg)
      Y.toColourEmbedding hV₀ j hU h hZ

attribute [local instance] preadditiveColours hasCoproductsColours in
/-- **Coherent sheaves on the tuples of points keep compact crystals**, as colours, if they are
induced from dualisable sheaves on a perfect cover. -/
theorem IsColourValue.isCardinalCompact_crystal [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} (hI : IsIdentityOnTuples S) {C : Prestack k}
    {q : C ⟶ tuplesDeRham X (Labels.{u} m)} (hq : IsPerfectCover q) {P P' : ColoursQCoh hm C}
    [ExactPairing P P'] {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))}
    (hθ : (pullbackColourMap hm q).IsUniversalArrowTo θ)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
    {Z : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hZ : sheafClass Z = pullbackClass (spreadProj X BG _) (sheafClass N)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (b.app _ (Z, A)) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨i, hi⟩ := exists_bunModules (hS := hS) (hG := hG)
  obtain ⟨Y⟩ := nonempty_orbitEmbedding_satakeFamily hH hχ hHd hη hS (i.app _ A)
  obtain ⟨V, -, hV⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  -- half-twisted crystals as modules
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.choose (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
      (isEquivalence_crystalsToFibre hG (m + 1))
  obtain ⟨M, hM, hMD⟩ := exists_relabelled
    (LabelledOperator.labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) hD
  have hM' : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) hD')))
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨G, hG', ⟨e⟩⟩ := exists_orbit_exterior hG hF hS hI hL hi Y hV hM' hO
    (isAction_trivial hS hG hL hF hone id hO) N
  obtain ⟨j⟩ := sheafClass_eq_iff.1 (hZ.trans (pullbackClass_sheafClass _ N))
  have := hM.1
  have := hM.2.1
  let r : hoObj ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z) ≅ hoObj (M.app _ G) :=
    (hoFunctor.map (V ≫ fibreMap Y.orbit Y.orbit_comp _)).toFunctor.mapIso j ≪≫ e
  rw [hb.isCardinalCompact_iff hL hF hi Y hV]
  exact isCardinalCompact_of_retract ⟨r.hom, r.inv, r.hom_inv_id⟩
    ((hM.isCardinalCompact_iff _ _).2 (isCardinalCompact_exterior (P' := P') hq hθ hA hG'))

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {L : StackLine W}
  {T : ClassicalPrestack k}

/-- **Integrals of compact crystals are compact.** -/
theorem isCardinalCompact_of_isUniversalArrowTo
    {M : (halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌} {G : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {η : (hoObj M : HoHalfTwistedProd L T) ⟶ (hoHalfTwistedFst L T).obj (hoObj G)}
    (hη : (hoHalfTwistedFst L T).IsUniversalArrowTo η)
    (hM : SSet.IsCardinalCompact.{u} Cardinal.aleph0 M) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 G := by
  have hF := preservesSmallColimits_halfTwistedFst L T
  have hc := isCocomplete_halfTwisted L
  have hc' := isCocomplete_halfTwistedProd L T
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwistedProd L T) hF
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_halfTwistedProd L T) hc'
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L T) hc hF
  exact (StableHomotopy.isCardinalCompact_iff hc G).2 (hη.factorsFiniteSums
    ((StableHomotopy.isCardinalCompact_iff hc' M).1 hM))

end SatakeTheory.CoarseFunctor

end

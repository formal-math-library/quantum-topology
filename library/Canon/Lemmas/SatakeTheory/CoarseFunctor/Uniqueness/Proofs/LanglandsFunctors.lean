import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.PlainMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.RatioIndependence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.SectionsAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.StructureSheafOrbit
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Uniqueness of Langlands functors

A Langlands functor is the value, on modules without labels, of a map from the family over the
sources of a Satake map to the spectral family, and the structure sheaf of the local systems
corepresents its first coefficient.  So it carries the sections of colours of a half-twisted crystal
to those of its image.  A sheaf on the local systems is determined by its sections of colours, so
there is at most one Langlands functor with a given compactly corepresented coefficient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_plainMap_of_hasLanglandsLaws`: the map of families.
* `SatakeTheory.CoarseFunctor.equivalent_sections_of_hasLanglandsLaws`: the sections of colours.
* `SatakeTheory.CoarseFunctor.areEquivalentFunctors_of_hasLanglandsLaws`: **uniqueness**.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)

include hG hGd hη hS

omit hGd hη [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] in
/-- **The part without scalars of the transformation** of a Langlands functor. -/
theorem exists_plainMap_of_hasLanglandsLaws (hLS : (localSystems X BG).IsPerfectArtinStack)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff ∧
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)))
      (_ : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
      (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S) ∧
      AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j) := by
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, hΦc, -, -, -, he, hce⟩, hs⟩ := hc
  refine ⟨isRightAdjointOn_of_sections hLS hΦ.proj hce hs, χ, hχ, ?_⟩
  obtain ⟨i, hi⟩ := exists_fromBunSheaves_plain (hχ := hχ) hS.1.choose
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hQ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨Ψ, hΨ, hΨΦ, hcc, hcolim⟩ := exists_plainMap (isCoCartesianFibration_satakeFamily hχ hS.1
    (hglobal L χ hχ) hlocal hQ) (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
    hΦ.proj hΦ.choose_spec.1 hΦ.choose_spec.2
  refine ⟨i, hi, Ψ, hΨ, hcc, hcolim, ?_, ?_⟩
  · rw [← Category.assoc, hΨΦ, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ hΦc
  obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
  obtain ⟨b, hb⟩ := exists_plainFibre_iso (QA := spectralFamily.proj X BG) moduleVertex_eq
  have hei : e = i ≫ a.hom := by
    have := isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose
    rw [← cancel_mono (InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
      (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl moduleVertex),
      ← cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι]
    have h₀ : InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
        (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl moduleVertex ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι =
        (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S :=
      Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, h₀, he, Category.assoc, reassoc_of% ha]
    exact hi.symm
  have hjb : (c ≫ j) ≫ b.hom = c ≫ spectralFamily.fromSheaves X BG := by
    rw [Category.assoc]
    exact congrArg (c ≫ ·) ((cancel_mono (fibre (spectralFamily.proj X BG) moduleVertex).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hb).trans hj)))
  have hib : (i ≫ InfinityCat.fibreMap Ψ hΨ _) ≫ b.hom =
      e ≫ InfinityCat.fibreMap Φ hΦ.proj moduleVertex := by
    have h₁ : InfinityCat.fibreMap Ψ hΨ (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ Ψ := Subcomplex.lift_ι _ _
    have h₂ : InfinityCat.fibreMap Φ hΦ.proj moduleVertex ≫ (fibre _ _).ι =
      (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
    rw [← cancel_mono (fibre (spectralFamily.proj X BG) moduleVertex).ι, hei]
    simp only [Category.assoc]
    rw [hb, h₂, reassoc_of% h₁, hΨΦ, reassoc_of% ha]
  exact areNaturallyEquivalent_of_comp_isIso b.isIso_hom (by rwa [hib, hjb])

/-- **A Langlands functor, followed by the sections of colours of sheaves on local systems**, gives
the sections of colours of half-twisted crystals. -/
theorem equivalent_sections_of_hasLanglandsLaws
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (hO : sheafClass O = 1)
    (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
    (hV : HasRestrictionValues (fromTupleSheaves X BG) YB.toColourEmbedding) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)))
      (_ : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι),
      ∀ YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A),
      AreNaturallyEquivalent (i ≫ fibreMap YA.map YA.map_proj _)
        (c ≫ j ≫ fibreMap YB.map YB.map_proj _) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨hR, χ, hχ, i, hi, Φ, hΦ, hcc, hcolim, hΦc, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hS hLS hc hj
  refine ⟨χ, hχ, i, hi, fun YA => ?_⟩
  obtain ⟨u, hu⟩ := exists_corepresentingEdge hΨ hΨc hR hO
    (isEquivalence_of_fromBunSheaves hi hG hS.1.choose) hje hF
  have h := equivalent_map_of_corepresenting hG hGd hη hS hi hj hje hO hA YA YB hV hΦ hcc hcolim
    hΦc u hu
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

/-- **Langlands functors are unique**, for a compactly corepresented coefficient. -/
theorem areEquivalentFunctors_of_hasLanglandsLaws
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c) (hc' : HasLanglandsLaws η S coeff c') :
    AreEquivalentFunctors c c' := by
  obtain ⟨A, Ψ, hA, hΨ, hΨc⟩ := hcoeff
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) hO hj
  obtain ⟨χ, hχ, i, hi, h⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hV
  obtain ⟨χ', hχ', i', hi', h'⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc' hje hj hO YB hV
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X BG)
    (PlainOperator.moduleObject 0)
  have := hje.1
  have := hje.2.1
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  obtain ⟨YA'⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ' hGd hη hS.1 (i'.app _ A)
  have e := (h YA).symm.trans
    ((equivalent_sections_of_isDetRatio hG hS.1 hi hi' YA YA').trans (h' YA'))
  have e' := areNaturallyEquivalent_of_isFullyFaithful (hff _)
    (f := c ≫ j) (g := c' ≫ j) (by rwa [Category.assoc, Category.assoc])
  have := (isEquivalence_of_fromBunSheaves hi hG hS.1.choose).1
  exact CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isFullyFaithful hje.isFullyFaithful e')

end SatakeTheory.CoarseFunctor

end

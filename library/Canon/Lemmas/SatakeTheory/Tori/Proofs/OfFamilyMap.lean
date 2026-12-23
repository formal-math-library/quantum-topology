import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.IdentifiesFibre
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.TrivialColour
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.Sections.ModuleFibre
import Canon.Lemmas.LanglandsTheory.Sections.Proofs.BaseChangeSections
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SatakeLift
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.Assembly
import Canon.Lemmas.LanglandsTheory.Tori.SatakeSourceFibration
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration
import Canon.Lemmas.SatakeTheory.Tori.StrictStructure
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Langlands functors from maps of families

A map from the family over the sources of a Satake map to the spectral family that keeps the values
of operations, colimits, and up to natural equivalence scalars and colours makes the functor that it
underlies a Langlands functor, for every coefficient that is global sections of it.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.

## Main results

* `SatakeTheory.Tori.hasLanglandsLawsFor_of_familyMap`: the functor is a Langlands functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra

namespace SatakeTheory.Tori

/-- Maps into a fibre on which a map of families is an isomorphism lift along it. -/
theorem exists_lift_of_isIso_fibreMap {A B C T : SSet.{u}} {p : A ⟶ T} {q : B ⟶ T} {f : A ⟶ B}
    (h : f ≫ q = p) {s : T _⦋0⦌} (hf : IsIso (fibreMap f h s)) (F : C ⟶ fibre q s) :
    ∃ e : C ⟶ fibre p s, e ≫ (fibre p s).ι ≫ f = F ≫ (fibre q s).ι := by
  refine ⟨F ≫ inv (fibreMap f h s), ?_⟩
  have : fibreMap f h s ≫ (fibre q s).ι = (fibre p s).ι ≫ f := Subcomplex.lift_ι _ _
  rw [← this, Category.assoc, IsIso.inv_hom_id_assoc]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The functor that a map of families underlies is a Langlands functor**: the map goes from the
family over the sources of a Satake map to the spectral family, keeps values and colimits, scalars
and colours up to natural equivalence, and the coefficient is global sections of the functor. -/
theorem hasLanglandsLawsFor_of_familyMap (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hY : (localSystems X BG).IsPerfectArtinStack)
    (hS : IsSatakeMap P Pd η S) {Φ : satakeFamily hχ S ⟶ spectralFamily X BG}
    (hq : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S)
    (hΦe : PreservesLocallyCoCartesianEdges (satakeFamily.proj hχ S) (spectralFamily.proj X BG) Φ)
    (hΦ : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hq s))
    (hsc : AreNaturallyEquivalentOver (scalarFamily.proj k) (Φ ≫ spectralFamily.keepScalars X BG)
      (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ spectralFamily.keepColours X BG) (pullback.snd _ S))
    {e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}
    (he : e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ hq moduleVertex)
      (c ≫ spectralFamily.fromSheaves X BG))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG)))
      c coeff) :
    HasLanglandsLawsFor η S hχ coeff c := by
  -- the two families
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hA' := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hB.1
  -- the map made strict on scalars
  have := innerFibration_scalarFamily_proj k
  obtain ⟨Φ', h, hq', hsc'⟩ := exists_strict_structure (spectralFamily.keepScalars_proj X BG)
    (isIsofibration_keepScalars X BG) Φ hsc
  have hq'' := hq'.trans hq
  have hfib := fun s => AreNaturallyEquivalentOver.fibreMap (p := satakeFamily.proj hχ S)
    (hF := hq) (hG := hq'') h s
  have hedge : PreservesLocallyCoCartesianEdges (satakeFamily.proj hχ S)
      (spectralFamily.proj X BG) Φ' := fun a ha =>
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB _).1
      (FamilyTransform.isCoCartesianEdge_app_of_areNaturallyEquivalentOver h a
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB _).2 (hΦe a ha)))
  have hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ' hq'' s) := fun s =>
    have := quasicategory_fibre (spectralFamily.proj X BG) s
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (hfib s)).1 (hΦ s)
  have := (isCoCartesianFibration_representationFamily X BG).1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_of_innerFibration (spectralFamily.proj X BG)
  have hcol' := areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_comp_base
    (spectralFamily.keepColours X BG) (spectralFamily.keepColours_proj X BG)
    (areNaturallyEquivalentOver_symm h)) hcol
  have := quasicategory_fibre (spectralFamily.proj X BG) moduleVertex
  have hc' := ((hfib moduleVertex).symm.comp_left e).trans hc
  -- the actions and global sections
  have hv : HasActionValues (satakeFamily.proj hχ S) := fun x f _ _ hf _ => by
    obtain ⟨a, h₁, h₂, h₃⟩ := hA'.2 x f hf
    exact ⟨a, h₁, h₂, (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA' a).1 h₃⟩
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have heP := Sections.isEquivalence_fromComplexes (k := k)
  have heB := SpectralFibre.isEquivalence_fromSheaves X BG
  obtain ⟨G, ⟨adj⟩⟩ := Prestack.exists_adjunction_underlyingPullback
    (isCoCartesianFamily_moduleFamilyProj k) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange
    (Prestack.toPoint (localSystems X BG)) heB.1 heP.1 hY
    (Prestack.isPerfectArtinStack_pointPrestack k)
  exact ⟨Φ', e, ⟨⟨hq'', hedge, hcolim⟩, hcol', hsc', hv,
    isUnitalAt_satakeFamily_of_actsAsProjection hχ (hglobal L χ hχ) hlocal hA hS.1
      (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
      (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hglobal L χ hχ) hlocal hA),
    he, hc'⟩, Sections.hasSections_spectralFamily (Sections.hasSectionsBaseChange hY) heP heB adj Φ'
      hq'' hedge hsc' hc' ((isRightAdjointOn_iff adj c coeff).1 hcoeff)⟩

end SatakeTheory.Tori

end

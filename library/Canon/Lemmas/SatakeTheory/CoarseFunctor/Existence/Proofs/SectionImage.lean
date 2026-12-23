import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# Sections of the Satake family that come from the spectral family

The family over the sources of a Satake map and the spectral family embed in the sections of
colours.  If universal colours of the first preserve colimits and exterior products generate the
half-twisted crystals on the bundles with tuples of points, then all sections of the first family
come from the second one as soon as those of half-twisted crystals on the bundles do, and there is a
Langlands functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.map_mem_fibrewiseImage_satakeFamily`
* `SatakeTheory.CoarseFunctor.exists_hasLanglandsLawsFor_of_sections`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hG : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k Hd η)
  (hLS : (localSystems X BG).IsPerfectArtinStack) (hS : IsSatakeMap P Pd η S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hgen : ∀ n, GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ m, Small.{u} (K.obj m))
    (twistedExteriorCrystals L (pointsStack X (ULift.{u} (Fin (n + 1))))))
  -- the embeddings in the sections of colours
  (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
  (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
  (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
    IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
  (hcA : ∀ {n : ℕ} {T : LabelledOperator.{u + 1}},
    LabelledOperator.proj.obj T = PlainOperator.moduleObject n → SSet.PreservesSmallColimits.{u}
      (fibreMap YA.adjoint YA.isOver.2.1 (nerveEquiv.symm T)))
  (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
  (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
  -- sections of half-twisted crystals on the bundles
  (h₀ : ∀ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
    YA.map.app _ (i.app _ F).1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hη hLS hcA hVB in
/-- Colours have parts if universal colours of the family over the sources keep colimits. -/
theorem hasParts_of_adjoint {n : ℕ} (T : LabelledOperator.{u + 1})
    (hT : LabelledOperator.proj.obj T = PlainOperator.moduleObject n) :
    ColourEmbedding.HasParts.{u, u} YA YB (nerveEquiv.symm T) := by
  have := (isCoCartesianFibration_representationFamily X BG).1
  exact ColourEmbedding.hasParts_of_adjoint (hcA hT)
    (preservesSmallColimits_adjoint_spectralFamily YB hη hLS
      (fun l _ hE => hVB.exists_values (isEquivalence_fromTupleSheaves X BG) l hE) hT)

include hG hη hLS hS hi hgen hYA hYB hcA hff hVB h₀

/-- **All sections of the family over the sources of a Satake map come from the spectral family** if
those of half-twisted crystals on the bundles do. -/
theorem map_mem_fibrewiseImage_satakeFamily (x) :
    YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hr := isCoCartesianFibration_representationFamily X BG
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hA)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)).1
  refine Tori.map_mem_fibrewiseImage_satakeFamily hS.1 (hglobal L χ hχ) hlocal hA hS.2.1 hgen YA YB
    hYA hYB (fun n => ?_) (fun x => ?_) x
  · exact isClosedUnderSmallColimits_map_satakeFamily hS.1 (hglobal L χ hχ) hlocal hA YA YB (hff _)
      (preservesSmallColimits_map_spectralFamily YB hη hLS fun l _ hE =>
        hVB.exists_values (isEquivalence_fromTupleSheaves X BG) l hE)
      (hasParts_of_adjoint hη hLS YA YB hcA hVB)
  · obtain ⟨-, -, g, -, hg⟩ := isEquivalence_of_fromBunSheaves hi hG hS.1.choose
    obtain ⟨e, he⟩ := hg.exists_edge x
    have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
    obtain ⟨y, e', he'⟩ := (ColourEmbedding.map_mem_fibrewiseImage_iff hr _).1 (h₀ (g.app _ x))
    exact (ColourEmbedding.map_mem_fibrewiseImage_iff hr x).2 ⟨y,
      exists_invertible_composite_edge he' (he.map (InfinityCat.fibreMap YA.map YA.map_proj _))⟩

/-- **A Langlands functor exists** if sections of half-twisted crystals on the bundles come from the
spectral family. -/
theorem exists_hasLanglandsLawsFor_of_sections
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : ∀ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) →
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) →
      ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
        AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j) →
        IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff) :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
      SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLawsFor η S hχ coeff c := by
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  exact exists_hasLanglandsLawsFor_of_embeddings hi hG hη hLS hS hje hj YA YB hYA hYB hff
    (map_mem_fibrewiseImage_satakeFamily hG hη hLS hS hi hgen YA YB hYA hYB hcA hff hVB h₀)
    (fun Φ hΦ hcc hY => preservesSmallColimits_fibreMap (hglobal L χ hχ) hS.1 hlocal
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) YA YB hΦ hcc hY
      (fun _ => hff _) fun _ => hasParts_of_adjoint hη hLS YA YB hcA hVB) hc

end SatakeTheory.CoarseFunctor

end

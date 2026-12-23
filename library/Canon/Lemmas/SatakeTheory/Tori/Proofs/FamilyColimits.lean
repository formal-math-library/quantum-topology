import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpectralLabelChange
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PartColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TupleColimits
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Colimits and maps from the Satake family to the spectral family

The Satake family and the spectral family are embedded in the sections of representations by values
of colours.  A map between them that is compatible with the embeddings preserves small colimits over
the module with labels, if parts of representations are jointly conservative and colours with these
parts have, up to equivalences, the values of functors whose right adjoints preserve small colimits.

## Main results

* `SatakeTheory.Tori.preservesSmallColimits_fibreMap_moduleObject`
* `SatakeTheory.Tori.preservesSmallColimits_fibreMap`: over all operators without scalars.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}

/-- The spectral family has small colimits over the module with labels. -/
theorem isCocomplete_fibre_spectralFamily (n : ℕ) :
    SSet.IsCocomplete.{u} (fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)) : SSet.{u + 1}) := by
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X BG).1
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke)) (ComposableArrows.ext₀ rfl :
      (nerveMap PlainOperator.toHecke).app (op ⦋0⦌)
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)) =
          nerveEquiv.symm (HeckeActionOperad.moduleObject n))
  have := quasicategory_fibre (spectralFamily.proj X BG)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n))
  exact FurtherTheory.hasSmallColimits_of_isEquivalence (isEquivalence_of_isIso e.inv)
    (FurtherTheory.hasSmallColimits_of_isEquivalence
      (ModuleLabels.isEquivalence_fromTupleSheaves X BG n) (Prestack.isCocomplete_qcoh _))

variable [Algebra.FiniteType k H] [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {colA : plainPart (satakeFamily.proj hχ S) ⟶ representationFamily X BG}
  {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}

/-- **Maps from the Satake family to the spectral family preserve small colimits** over the module
with labels, if they are compatible with fully faithful embeddings by values of colours and the
colours have parts. -/
theorem preservesSmallColimits_fibreMap_moduleObject
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      colA)
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      colB)
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (e : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map) {n : ℕ}
    (hff : InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))))
    (h : ∀ T : LabelledOperator.{u + 1},
      LabelledOperator.proj.obj T = PlainOperator.moduleObject n →
        ColourEmbedding.HasParts.{v, u} YA YB (nerveEquiv.symm T)) :
    SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))) := by
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hp).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  refine YA.preservesSmallColimits_fibreMap_of_parts YB
    (isCoCartesianFibration_representationFamily X BG) hΦ e (isCocomplete_fibre_spectralFamily n)
    (fun f hf => ?_) (ColourEmbedding.labelColimits_pullback hp fun f K _ a b hab ha =>
      ModuleFibre.preservesSmallColimits_of_carries_satakeFamily hG hS hL hA hab ha)
    (ColourEmbedding.labelColimits_pullback hB fun f K _ a b hab ha =>
      preservesSmallColimits_of_carries_spectralFamily f hab ha) fun d => ?_
  · have := quasicategory_fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))
    have := e.innerFibration
    have := quasicategory_fibre (SectionFamily.proj (nerveMap LabelledOperator.proj) (pullback.snd
      (representationFamily.proj X BG) (nerveMap LabelledOperator.colours)))
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))
    obtain ⟨h⟩ := nonempty_fullyFaithful_hoFunctor hff.toQuasicategory
    exact (isInvertibleEdge_iff_isIso_class f).2 (@isIso_of_reflects_iso _ _ _ _ _ _ _ _
      ((isInvertibleEdge_iff_isIso_class _).1 hf) h.reflectsIsomorphisms)
  · obtain ⟨t, ht⟩ := d
    obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
    exact h T (nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans
      (app_fibre_vertex ⟨_, ht⟩)))

/-- **Maps from the Satake family to the spectral family preserve small colimits** if they preserve
coCartesian edges, are compatible with embeddings by values of colours that are fully faithful over
the module with labels, and the colours have parts. -/
theorem preservesSmallColimits_fibreMap
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (e : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hff : ∀ n, InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))))
    (h : ∀ (n : ℕ) (T : LabelledOperator.{u + 1}),
      LabelledOperator.proj.obj T = PlainOperator.moduleObject n →
        ColourEmbedding.HasParts.{v, u} YA YB (nerveEquiv.symm T)) (s) :
    SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s) := by
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hr := isCoCartesianFibration_representationFamily X BG
  have hB' : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hB
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hp).1
  have := hr.1
  have hcA := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hcB := plainPart_colours (spectralFamily.keepColours_proj X BG)
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
  exact preservesSmallColimits_fibreMap_of_pairs hcA hcB hB' hΦ hcc
    (ColourEmbedding.areNaturallyEquivalentOver_colours hr hcA hcB
      (isCoCartesianEdge_plainPart_colours hp
        (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
      (isCoCartesianEdge_plainPart_colours hB
        (isCoCartesianEdge_spectralFamily_keepColours X BG)) YA YB e)
    (exists_value_satakeFamily hχ hS hG hL hA (ModuleFibre.forgetColours Y.points Y.size)
      (fun _ => rfl) Function.bijective_id hcA)
    (exists_value_spectralFamily X BG (ModuleFibre.forgetColours Y.points Y.size)
      (fun _ => rfl) Function.bijective_id hcB)
    (preservesSmallColimits_fibreMap_moduleObject hG hS hL hA YA YB hΦ e (hff _) (h _))

end SatakeTheory.Tori

end

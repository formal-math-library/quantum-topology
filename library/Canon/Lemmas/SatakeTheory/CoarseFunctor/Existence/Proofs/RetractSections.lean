import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FurtherSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ImageSummands
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelledSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SectionsNearPoint
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ConvolvedValues

/-!
# Sections of colours near a point come from local systems

Let `F` be a half-twisted crystal on the stack of bundles, with sheaf `M` over the Ran space.  Near
a point let `M` be a direct summand of a sheaf `Q` that comes from the local systems.  Then the
section of colours of `F` is a direct summand of that of a sheaf on local systems: both are the
adjuncts of their values at colours with a further label at this point.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ColourEmbedding.HasColourSections.equivalent_values`: the values at all labels.
* `SatakeTheory.CoarseFunctor.exists_retract_sections`: the direct summand.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

open CoarseFunctor

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {A N : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}} {col : A ⟶ representationFamily X BG}
  (Y : ColourEmbedding q (representationFamily.proj X BG) col)
  (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)))

include ht' in
/-- **Sheaves with the sections of colours of modules** have the same values at all labels. -/
theorem ColourEmbedding.HasColourSections.equivalent_values
    {μ : N ⟶ QCoh (ranSpread X BG)} (hμ : Y.HasColourSections ht i μ) (F : N _⦋0⦌) :
    AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (coloursAtLabels X BG ((fibreMap Y.map Y.map_proj _).app _ (i.app _ F)))
      (lift (SSet.const (μ.app _ F)) (nerveMap NewLabels.toLabelSet) ≫
        FurtherNotions.ranReading X BG) := by
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (lift (SSet.const F) (𝟙 (nerve (NewLabels.{u + 1} 0))))
      (Y.areNaturallyEquivalentOver_labelledSheaves ht ht' i hμ)
  have ha : (i ≫ fibreMap Y.map Y.map_proj _) ≫ (fibre _ _).ι = (i ≫ (fibre _ _).ι) ≫ Y.map :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← Y.whiskerLeft_colourSectionValues (comp_fibre_ι i) ha, lift_braiding_hom_assoc,
    lift_whiskerLeft_assoc, SSet.const_comp] at h
  refine (congrArg (AreNaturallyEquivalentOver _ _) ?_).mp h
  rw [labelledSheaves, ← Category.assoc, lift_map, SSet.const_comp, Category.id_comp]

end

namespace CoarseFunctor

open ModuleFibre SatakeTheory.Tori ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.Smooth k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hG : HopfAlgebra.IsReductive k H)
  (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  (hLS : (localSystems X BG).IsPerfectArtinStack) (hS : IsSatakeMap P Pd η S)
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
  (hYB : YB.orbit = evaluationOrbit x₀ ht)

include hG hGd hη hLS hS ht' hYB in
/-- **Sections of colours near a point**: if near the point the sheaf of a half-twisted crystal is a
direct summand of one that comes from the local systems, then the section of colours of the crystal
is a direct summand of one from the spectral family. -/
theorem exists_retract_sections {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
    (hμ : YA.HasColourSections ht i μ) {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (x : (Prestack.algebraPoints X).sections)
    {Q : (QCoh (ranSpread X BG) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract ((sheafPullback ((spreads X BG).map (FramedFamily.toSubsets
        (FramedFamily.all x).obj) ≫ (allSpreadIso X BG).hom)).obj (hoObj (μ.app _ F)))
      ((sheafPullback ((spreads X BG).map (FramedFamily.toSubsets
        (FramedFamily.all x).obj) ≫ (allSpreadIso X BG).hom)).obj (hoObj Q)))
    {M : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((underlyingPullback (ranEvaluation X BG)).app _ Q)
      ((underlyingPullback (prod.fst (localSystems X BG) (ranSpace X))).app _ M))
    (hθ : ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X BG) (edgeHo θ) Z)) :
    ∃ d, Nonempty (Retract (hoObj ((fibreMap YA.map YA.map_proj _).app _ (i.app _ F)))
      (hoObj ((fibreMap YB.map YB.map_proj (nerveEquiv.symm (PlainOperator.moduleObject 0))).app _
        d))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hp := isCoCartesianFibration_satakeFamily hχ hS.1 (hC L χ hχ) hL hF
  have hB := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hr := isCoCartesianFibration_representationFamily X BG
  have hpA : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hp
  have hpB : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  have := hpA.1
  have := hpB.1
  -- a colour at the point
  let J : NewLabels.{u + 1} 0 := ⟨0, Fin.elim0⟩
  let z := FramedFamily.constantPoint (Labels.{u} J.card) x
  have hz := isUniversallyLeftAdjointable_toTuples X z
  have hz' := leftFibrations_toTuples X z
  obtain ⟨N, v, hv⟩ := exists_universalSheaf (hm := hm) hz (𝟙_ _)
  obtain ⟨B, hB'⟩ := exists_sheafClass_eq
    (pullbackClass (spreadProj X BG (Labels.{u} J.card)) (sheafClass N))
  obtain ⟨w, T, hT⟩ := exists_isTensorWithColour (Q := J)
    ((fromSpreadSheaves X BG J.card).app _ B) hr (splitsFibre_keepColour X BG)
  obtain ⟨h₁, h₂, G, adj, hadj⟩ := exists_adjunction_isTensorWithColour hη hGd hLS hT
  obtain ⟨Φ, hΦ⟩ := exists_sectionsNearPoint (A := (toSheafColours _).obj (hoObj N)) hv hB' hT hadj
  -- the automorphic side
  have hcA := plainPart_colours (satakeFamily_colours_proj hχ hS.1)
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hL hF hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hC L χ hχ) hL hF)
  obtain ⟨a⟩ := hΦ _ _ (hμ.equivalent_values ht ht' _ i F)
    (exists_furtherSections hpA hr hcA (isCoCartesianEdge_plainPart_colours hp
      (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hC L χ hχ) hL hF))
      (fun f hact hl => exists_value_satakeFamily hχ hS.1 (hC L χ hχ) hL hF f hact hl hcA)
      (YA.actsByConvolution hpA) hT hadj fun hb hu => exists_isCouniversalAction_satakeFamily hS.1
        (hC L χ hχ) hG hS.2.1 hU hB' hz hz' hv hb hu _)
  -- the spectral side
  have hcB := plainPart_colours (spectralFamily.keepColours_proj X BG)
  obtain ⟨d, ⟨j⟩⟩ := exists_map_iso_ranColours hη hLS x₀ ht ht' YB hYB θ hθ
  have hY : YB.ActsByConvolution := by
    intro K s v v' hv hv' hvv' a ha
    rw [hYB] at ha ⊢
    exact areNaturallyEquivalentOver_evaluationOrbit_convolve x₀ ht ht' hv hv' hvv' ha
  have hd : YB.HasColourSections ht (SSet.const d : Δ[0] ⟶ _) (SSet.const Q) := by
    have := SectionFamily.innerFibration_proj (π := LabelledOperator.proj.{u + 1})
      (hr.of_isPullback (IsPullback.of_hasPullback (nerveMap LabelledOperator.coloursLast.{u + 1})
        (representationFamily.proj X BG)).flip).1
    have : Quasicategory (lastSections X BG) := quasicategory_fibre _ _
    obtain ⟨f, hf⟩ := InfinityCat.exists_isInvertibleEdge_of_iso j.symm
    have h := areNaturallyEquivalent_const_of_edge (P := Δ[0]) f hf
    refine (congrArg₂ AreNaturallyEquivalent (SSet.const_comp _ _) ?_).mpr h
    rw [SSet.const_comp]
    rfl
  have hd' := hd.equivalent_values ht ht' _ _ (SSet.yonedaEquiv (𝟙 Δ[0]))
  rw [const_app_zero, const_app_zero] at hd'
  obtain ⟨b⟩ := hΦ _ _ hd'
    (exists_furtherSections hpB hr hcB (isCoCartesianEdge_plainPart_colours hB
      (isCoCartesianEdge_spectralFamily_keepColours X BG))
      (fun f hact hl => exists_value_spectralFamily X BG f hact hl hcB)
      hY hT hadj fun hb hu => exists_isCouniversalAction_spectralFamily hz hz' hv hB' hb hu _)
  exact ⟨d, ⟨(Retract.ofIso a).trans ((r.map Φ).trans (Retract.ofIso b.symm))⟩⟩

end CoarseFunctor

end SatakeTheory

end

import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SatakeGeneration
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LabelInduction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusColimits

/-!
# Sections of the Satake family that come from local systems

The family over the sources of a Satake map and the spectral family are mapped to the sections of
colours.  All sections of the first family come from the second one as soon as this holds over the
module without labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.preservesSmallColimits_adjoint_spectralFamily`
* `SatakeTheory.Tori.preservesSmallColimits_map_spectralFamily`
* `SatakeTheory.Tori.isClosedUnderSmallColimits_map_satakeFamily`
* `SatakeTheory.Tori.map_mem_fibrewiseImage_satakeFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}

/-- **Universal colours of sheaves on local systems with tuples preserve colimits.** -/
theorem preservesSmallColimits_adjoint_spectralFamily
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      colB) (hη : IsClassifyingStack k Hd η) (hW : IsPerfectArtinStack (localSystems X BG)) {s : ℕ}
    (hYB : ∀ {m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
          (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
          (E ≫ fibreMap YB.orbit YB.orbit_comp _)) {T : LabelledOperator.{u + 1}}
    (hT : LabelledOperator.proj.obj T = PlainOperator.moduleObject s) :
    SSet.PreservesSmallColimits.{u}
      (fibreMap YB.adjoint YB.isOver.2.1 (nerveEquiv.symm T)) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := (isCoCartesianFibration_representationFamily X BG).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  obtain ⟨_, m, l⟩ := T
  obtain rfl := hT
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG l
  obtain ⟨M, hM, hMv⟩ := hYB l hE'
  have := quasicategory_dgAlgebra k
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_cocontinuous_pushforward_of_perfect_fibres
    (restrictToTuple X BG (Labels m)) (hasPerfectFibres_restrictToTuple X hη hW _) (hQ _) (hQ _)
  have hC := hE.2.1
  have hD := hM.2.1
  obtain ⟨P, ⟨a⟩, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (C := ⟨_, hQ _⟩) (D := ⟨_, hC⟩)
    (Φ := ObjectProperty.homMk E) hE
  obtain ⟨a'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
  have h := YB.preservesSmallColimits_adjoint_comp a' adj hG hM hMv
  have e := areNaturallyEquivalent_comp_of_iso (𝟙 (⟨_, hD⟩ : SSet.QCat.{u + 1}))
    (ObjectProperty.homMk (InfinityCat.fibreMap YB.adjoint YB.isOver.2.1 _)) ε
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1
    (PresentableObj.preservesSmallColimits_comp h hE.preservesSmallColimits)

/-- **Sheaves on local systems with tuples have sections of colours compatibly with colimits.** -/
theorem preservesSmallColimits_map_spectralFamily
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      colB) (hη : IsClassifyingStack k Hd η) (hW : IsPerfectArtinStack (localSystems X BG)) {s : ℕ}
    (hYB : ∀ {m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
          (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
          (E ≫ fibreMap YB.orbit YB.orbit_comp _)) :
    SSet.PreservesSmallColimits.{u} (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} s))) := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  refine YB.preservesSmallColimits_map (isCoCartesianFibration_representationFamily X BG)
    (ColourEmbedding.labelColimits_pullback hB fun f K _ a b hab ha =>
      preservesSmallColimits_of_carries_spectralFamily f hab ha) (isCocomplete_newColours X BG s)
    (exists_transport_newColours X BG s) fun d => ?_
  obtain ⟨t, ht⟩ := d
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  exact preservesSmallColimits_adjoint_spectralFamily YB hη hW hYB
    (nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans (app_fibre_vertex ⟨_, ht⟩)))

section Satake

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- **Objects with sections from the spectral family are closed under small colimits** over every
module with labels. -/
theorem isClosedUnderSmallColimits_map_satakeFamily
    {colA : plainPart (satakeFamily.proj hχ S) ⟶ representationFamily X BG}
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      colA)
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      colB) {n : ℕ}
    (hff : InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))))
    (hc : SSet.PreservesSmallColimits.{u} (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))))
    (h : ∀ T : LabelledOperator.{u + 1},
      LabelledOperator.proj.obj T = PlainOperator.moduleObject n →
        ColourEmbedding.HasParts.{u, u} YA YB (nerveEquiv.symm T)) :
    IsClosedUnderSmallColimits.{u} (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)) : SSet.{u + 1})
      {x | YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map} := by
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hp).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  refine YA.isClosedUnderSmallColimits_map YB (isCoCartesianFibration_representationFamily X BG)
    (isCocomplete_fibre_spectralFamily n) hff hc
    (ColourEmbedding.labelColimits_pullback hp fun f K _ a b hab ha =>
      ModuleFibre.preservesSmallColimits_of_carries_satakeFamily hG hS hL hA hab ha)
    (ColourEmbedding.labelColimits_pullback hB fun f K _ a b hab ha =>
      preservesSmallColimits_of_carries_spectralFamily f hab ha) fun d => ?_
  obtain ⟨t, ht⟩ := d
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  exact h T (nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans
    (app_fibre_vertex ⟨_, ht⟩)))

/-- **All sections of the family over the sources of a Satake map come from the spectral family**, if
those over the module without labels do. -/
theorem map_mem_fibrewiseImage_satakeFamily (hI : IsIdentityOnTuples S)
    (hgen : ∀ n, GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ m, Small.{u} (K.obj m))
      (twistedExteriorCrystals L (pointsStack X (ULift.{u} (Fin (n + 1))))))
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (hcol : ∀ n, IsClosedUnderSmallColimits.{u} (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} (n + 1))) : SSet.{u + 1})
      {x | YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map})
    (h₀ : ∀ x : (fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)) : SSet.{u + 1}) _⦋0⦌,
      YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map) (x) :
    YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hcA := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hcB := plainPart_colours (spectralFamily.keepColours_proj X BG)
  have hccA := isCoCartesianEdge_plainPart_colours hp
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA)
  have hccB := isCoCartesianEdge_plainPart_colours hB
    (isCoCartesianEdge_spectralFamily_keepColours X BG)
  have hR := exists_isEquivalence_lift_representations X BG
  have hp' : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hB' : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hB
  refine ColourEmbedding.map_mem_fibrewiseImage hr hR YA YB hp' hB' hcA hcB hccA hccB
    (fun f hact hl => exists_value_satakeFamily hχ hS hG hL hA f hact hl hcA)
    (fun f hact hl => exists_value_spectralFamily X BG f hact hl hcB) (fun n x hx => ?_) x
  obtain _ | n := n
  · exact h₀ ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  · exact ColourEmbedding.map_mem_fibrewiseImage_of_generation YA YB hr hR hp' hB' hcA hcB hccA hccB
      (fun f hact hl => exists_value_satakeFamily hχ hS hG hL hA f hact hl hcA)
      (fun f hact hl => exists_value_spectralFamily X BG f hact hl hcB) hYA hYB
      (generatesUnderColimits_plainPart hS hI hG hL hA (hgen n)) (hcol n) h₀
      ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩

end Satake

end SatakeTheory.Tori

end

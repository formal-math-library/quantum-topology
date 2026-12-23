import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.RanSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.SectionTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ImageOfSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitAdjointColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues

/-!
# Sheaves over the Ran space of half-twisted crystals and colimits

Points of the Ran space of a curve are finite sets of points of the curve, and every one is the
range of a tuple.  So a functor to the sheaves on a prestack over the Ran space preserves small
colimits as soon as its restrictions to tuples do.  For the sheaves with the sections of colours of
half-twisted crystals these restrictions are universal colours, which preserve small colimits if the
crystal with the given orbit is compact.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.isInvertibleEdge_of_spreadRange`,
  `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_spreadRange`: restrictions to tuples.
* `SatakeTheory.CoarseFunctor.preservesSmallColimits_of_colourSections`: half-twisted crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral ClassicalLanglands
  LanglandsTheory SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open FurtherNotions (LabelSet ranSections isEquivalence_ranSections ranSections_value)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- An edge of sheaves over the Ran space is invertible if its restrictions to tuples are. -/
theorem isInvertibleEdge_of_spreadRange {x y : (QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y)
    (h : ∀ m, IsInvertibleEdge (e.map (underlyingPullback (spreadRange X W (Labels.{u} m))))) :
    IsInvertibleEdge e := by
  refine (isEquivalence_ranSections X W).isInvertibleEdge_of_map e
    (MarkedPair.isInvertibleEdge_sectionsOver (isCoCartesianFibration_representationFamily X W).1 _
      fun c => ?_)
  obtain ⟨I, rfl⟩ := nerveEquiv.symm.surjective c
  have hI : ranSections X W ≫ MarkedPair.sectionsOverValue (representationFamily.proj X W)
      (nerveMap LabelSet.toColour.{u}) (nerveEquiv.symm I) =
      underlyingPullback (spreadRange X W (Labels.{u} I.last)) ≫ fromSpreadSheaves X W I.last :=
    (cancel_mono (fibre _ _).ι).1
      ((comp_sectionsOverValue_ι (ranSections X W) (nerveEquiv.symm I)).trans
        ((ranSections_value X W I).trans (Category.assoc _ _ _).symm))
  exact isInvertibleEdge_of_edge_eq (f := (e.map (underlyingPullback (spreadRange X W _))).map
    (fromSpreadSheaves X W I.last)) (congrArg (fun f => f.app _ e.edge) hI.symm) ((h I.last).map _)

/-- **Small colimits of sheaves over the Ran space** are detected on tuples of points. -/
theorem preservesSmallColimits_of_spreadRange {N : SSet.{u + 1}} [Quasicategory N]
    {μ : N ⟶ QCoh (ranSpread X W)}
    (h : ∀ m, SSet.PreservesSmallColimits.{u}
      (μ ≫ underlyingPullback (spreadRange X W (Labels.{u} m)))) :
    SSet.PreservesSmallColimits.{u} μ := by
  have (Y : Prestack k) : Quasicategory (QCoh Y : SSet.{u + 1}) :=
    (isStableCategory_qcoh Y).quasicategory
  exact preservesSmallColimits_of_jointlyConservative
    (fun m => underlyingPullback (spreadRange X W (Labels.{u} m))) isInvertibleEdge_of_spreadRange
    (isCocomplete_qcoh _) (fun m => preservesSmallColimits_underlyingPullback_field _) h

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **The sheaves over the Ran space of half-twisted crystals** preserve small colimits in the
half-twisted crystal, if the other one is compact. -/
theorem preservesSmallColimits_of_colourSections (hH : HopfAlgebra.IsReductive k H)
    (hHd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hLS : (localSystems X BG).IsPerfectArtinStack)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
        ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
            (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
    (hμ : Y.HasColourSections ht i μ) : SSet.PreservesSmallColimits.{u} μ := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hF)
  have := hq.1
  have := (isStableCategory_halfTwisted L).quasicategory
  refine preservesSmallColimits_of_spreadRange fun m => ?_
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))).quasicategory
  obtain ⟨M, hM, -, hM₀⟩ := exists_newModuleCrystals hS (hG L χ hχ) hL hF hi Y.toColourEmbedding m
  obtain ⟨V, hV, hV'⟩ := exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (m + 1))
  have := hV.1
  have hQ := hV.2.1
  have : Quasicategory (fibre (pullback.snd (representationFamily.proj X BG)
    (nerveMap LabelledOperator.colours.{u + 1}))
      ((fibre _ _).ι.app _ (ColourEmbedding.newLabelVertex.{u} m)) : SSet.{u + 1}) := hQ
  have := hM.2.1
  -- the restriction to tuples is the universal colour of the pullback
  have e := (congrArg (i ≫ ·) (Y.toColourEmbedding.fibreMap_map_fibreValue
    (d := ColourEmbedding.newLabelVertex m))).trans (Category.assoc _ _ _).symm
  have h := ((congrArg (AreNaturallyEquivalent _) e).mp
    (Y.areNaturallyEquivalent_spreadRange ht ht' i hμ hV hV')).trans (hM₀.comp_right _)
  have hadj := preservesSmallColimits_adjoint_satakeFamily hH hHd hη hLS hS hI hi hA Y hone (n := 0)
    (T := ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩) rfl
  exact preservesSmallColimits_of_comp_isEquivalence hV
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).2
      (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_halfTwistedFst L _) hM.preservesSmallColimits) hadj))

end SatakeTheory.CoarseFunctor

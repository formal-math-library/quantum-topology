import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.ExteriorOrbit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.HalfTwistedExterior
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.CompactOrbits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.DiagonalEdges

/-!
# Universal colours preserve colimits

Let the family over the sources of a Satake map be embedded in the sections of colours by the orbit
of a compact half-twisted crystal on the stack of bundles.  Then the universal colours with an arrow
from their value to a module depend on the module by a functor that preserves small colimits: enough
colours have compact values.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.isCardinalCompact_orbit_of_labels`: labels of the module.
* `SatakeTheory.CoarseFunctor.preservesSmallColimits_adjoint_satakeFamily`: the universal colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {y : (fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) y)

include hS hG hL hA in
/-- **Compact values do not depend on the labels** of the module. -/
theorem isCardinalCompact_orbit_of_labels {s s' m : ℕ} {l : Fin s → Fin (m + 1)}
    {l' : Fin s' → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {V' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s', m, l'⟩)}
    (hV' : V' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {Z : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (h : SSet.IsCardinalCompact.{u} Cardinal.aleph0
      ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      ((V' ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hp : IsCoCartesianFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1})) :=
      .of_isPullback (.of_hasPullback _ _) (.of_isPullback (.of_hasPullback _ _) hQ)
  have := hp.1
  have := hA.1
  -- the object acted on
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have hy : (e₀.hom.app _ y).1 =
      (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1 :=
    congrArg (fun f : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶ _ => f.app _ y) he₀
  obtain ⟨M, hM⟩ := exists_carries hA (relabelModule _ Fin.elim0)
    ((SSet.const (e₀.hom.app _ y) :
      (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶ _) ≫ forgetSource hχ S _)
  -- values as actions
  have key {s : ℕ} {l : Fin s → Fin (m + 1)}
      {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
      (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι) :
      ∃ E : (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
          (nerveMap LabelledOperator.relabel.{u + 1}))
            (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) : SSet.{u + 1}) ⟶
          fibre (globalAutomorphicFamily.proj χ hχ)
            (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))),
        IsEquivalence E ∧ IsAction χ hχ id (fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) M
          ((V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ E) := by
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
      ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
        (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
      (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
      (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
    have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
      (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl
    have := quasicategory_fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel.{u + 1}))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
    have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (m + 1)))
    refine ⟨e.hom ≫ forgetSource hχ S _, isEquivalence_of_isIso _, ?_⟩
    exact isAction_orbit hS hG hL hA Y hy hV (a := (V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ e.hom)
      (by simp only [Category.assoc, he, InfinityCat.fibreMap, Subcomplex.lift_ι_assoc]) hM
  obtain ⟨E, hE, h₁⟩ := key hV
  obtain ⟨E', hE', h₂⟩ := key hV'
  have := hE.2.1
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (h₂.unique hG hL hA h₁) Z
  exact (hE'.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
    ⟨i.hom, i.inv, i.hom_inv_id⟩ ((hE.isCardinalCompact_iff _ _).2 h))

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **Universal colours of the family over the sources of a Satake map preserve small colimits** on
the orbit of a compact half-twisted crystal, if structure sheaves with one label act trivially. -/
theorem preservesSmallColimits_adjoint_satakeFamily (hH : HopfAlgebra.IsReductive k H)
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
    {n : ℕ} {T : LabelledOperator.{u + 1}}
    (hT : LabelledOperator.proj.obj T = PlainOperator.moduleObject n) :
    SSet.PreservesSmallColimits.{u} (fibreMap Y.adjoint Y.isOver.2.1 (nerveEquiv.symm T)) := by
  obtain ⟨T, m, l⟩ := T
  obtain rfl : T = PlainOperator.moduleObject n := hT
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨V, hV, hV'⟩ := exists_newColours_of_spreadSheaves X BG l
  obtain ⟨V₀, -, hV₀⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  -- half-twisted crystals as modules
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.choose (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
      (isEquivalence_crystalsToFibre (hG L χ hχ) (m + 1))
  obtain ⟨M, hM, hMD⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject n, m, l⟩ : LabelledOperator.{u + 1}) hD
  have hM' : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre (hG L χ hχ) (m + 1) ≫ (fibre _ _).ι :=
    (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans
      (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) hD')))
  have hp : IsCoCartesianFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel.{u + 1})) :=
      .of_isPullback (.of_hasPullback _ _) (.of_isPullback (.of_hasPullback _ _)
        (isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hF))
  have := hp.1
  have hR : IsCoCartesianFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_representationFamily X BG)
  have := hR.1
  obtain ⟨a⟩ := Y.isOver.exists_fibreAdjunction
    (nerveEquiv.symm (⟨PlainOperator.moduleObject n, m, l⟩ : LabelledOperator.{u + 1}))
  have := hM.1
  have := hM.2.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨C, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} m)
  refine preservesSmallColimits_of_spread (hm := hm) hη hHd hLS hq a
    (isStableCategory_of_isEquivalence hM (isStableCategory_halfTwistedProd L _))
    (FurtherTheory.hasSmallColimits_of_isEquivalence hM (isCocomplete_halfTwistedProd L _)) hV
    (fun P P' _ N θ hθ => ?_) (fun Z Z' j U hU h hZ => ?_)
  · obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} m)))
    obtain ⟨G, hG', ⟨i⟩⟩ := exists_orbit_exterior (hG L χ hχ) hF hS hI hL hi Y hV' hM' hO
      (isAction_trivial hS (hG L χ hχ) hL hF hone id hO) N
    exact isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩
      ((hM.isCardinalCompact_iff _ _).2 (isCardinalCompact_exterior (P' := P') hq hθ hA hG'))
  · exact isCardinalCompact_orbit_of_labels hS (hG L χ hχ) hL hF Y hV₀ hV'
      (isCardinalCompact_orbit_of_dualisable hH hS (hG L χ hχ) (fun hg =>
        carries_colourAction_of_isPair hS (hG L χ hχ) hL hF hone (sheafClass_structureSheaf _) hg)
        Y.toColourEmbedding hV₀ j hU h
          (isCardinalCompact_orbit_of_labels hS (hG L χ hχ) hL hF Y hV' hV₀ hZ))

end SatakeTheory.CoarseFunctor

end

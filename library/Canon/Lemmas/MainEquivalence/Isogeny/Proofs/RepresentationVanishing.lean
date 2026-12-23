import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RegularVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationRetracts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VanishingGenerators
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SpectralFunctor
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Unique.KeptValues

/-!
# Values at representations off an isogeny

Objects of the categories of representations over separate labels are direct summands of products of
the regular representation, which is a sum of finite-dimensional ones.  So a functor to the
half-twisted sheaves of a group that preserves values and colimits is governed by its values at
finite-dimensional representations with one label: if these vanish on the Beilinson–Drinfeld
Grassmannian at the points that do not lift along an isogeny, all its values vanish at the chains
over fields that do not lift.

## Main results

* `MainEquivalence.grassmannianRestriction_mem_of_stepObjects`: the regular representation.
* `MainEquivalence.isZeroAtFields_of_representations`: all values.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors AlgebraicGeometry HopfAlgebra
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
  SatakeTheory.LocalHecke InfinityCat.mappingFibration
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.OneLabel (mem_zeroCrystals_iff zeroOver_crystalPullback)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {W : Prestack k}
  {η : classifyingPoints k Hd ⟶ W.obj} (hφ : DetTransfer.{u, u + 1} φ)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X))] (hH₂ : IsReductive k H₂) (hHd : IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η)

section RegularRepresentation

variable {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
  {Γ : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k Hd))) ⥤ sheafColours W}
  (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k Hd))) ⊣ Γ)
  {w : (representationFamily X W : SSet.{u + 1}) _⦋0⦌}
  (hw : stepObjects X (toSkeleton (Γ.obj (𝟙_ _)))
    ((mapHo (restrictToClasses f)).obj (HomotopyCategory.mk w)))

include hHd hη hf adj hw

/-- **The value at the regular representation** vanishes off the lifts on the Grassmannian when
those at finite-dimensional ones do. -/
theorem grassmannianRestriction_mem_of_stepObjects
    {Φ : representationFamily X W ⟶ localHeckeSheaves k H₂ X}
    (hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X) = representationFamily.proj X W)
    (hΦc : SSet.PreservesSmallColimits.{u}
      (InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (steps.{u + 1} 1))))
    (hV : ∀ (V : FDComod.{u, u} k Hd) (F : (representationFamily X W : SSet.{u + 1}) _⦋0⦌),
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F → ∀ hM,
        grassmannianRestriction (n := 0) (Φ.app _ F) hM ∈
          zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂))) (hM) :
    grassmannianRestriction (n := 0) (Φ.app _ w) hM ∈
      zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂)) := by
  have hL := (leftFibrations_chains (X := X) hH₂).1
  have hΦ' (w) : (Φ.app _ w).1 = (representationFamily.proj X W).app (op ⦋0⦌) w :=
    congrArg (fun g : _ ⟶ nerve FactorisationOperad.{u + 1} => g.app (op ⦋0⦌) w) hΦ
  have hv : w ∈ (fibre (representationFamily.proj X W)
      (nerveEquiv.symm (steps.{u + 1} 1))).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((hΦ' w).symm.trans hM)
  -- the chains that come from points of the Grassmannian which do not lift
  let O := pointsOff (grassmannianMap (X := X) hφ 0 hH₂)
  let A : Set (localFibre hL (colourIdentity (steps 1) (0 : Fin 1))).obj :=
    {a | ∃ z ∈ O, Nonempty ((grassmannianChains hL 0).obj z ⟶ a)}
  have h := colourCrystal_mem_of_stepObjects hf hL hHd hH₂ hη adj hΦ hΦc (A := A)
    (fun V F hF => ?_) (v := ⟨w, hv⟩) hw
  · obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH₂ (n := 0)
      ((InfinityCat.fibreMap Φ hΦ _).app _ ⟨w, hv⟩) hM
    exact (mem_zeroCrystals_iff (M := hoObj _)).2 ((zeroOver_crystalPullback
      (F := grassmannianChains hL 0) (O := A) (O' := O) (fun z hz => ⟨z, hz, ⟨𝟙 _⟩⟩)
        ((mem_zeroCrystals_iff (M := hoObj _)).1 h)).of_iso e.symm)
  · have hM' := (hΦ' F.1).trans ((vertex_mem_fibre_iff _ _ _).1 F.2)
    obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH₂ (n := 0)
      ((InfinityCat.fibreMap Φ hΦ _).app _ F) hM'
    exact (mem_zeroCrystals_iff (M := hoObj _)).2 (SatakeTheory.MainEquivalence.zeroOver_reached
      (grassmannianChains hL 0) (O := O) (fun f h => pointsOff_of_hom f h)
        (((mem_zeroCrystals_iff (M := hoObj _)).1 (hV V F.1 hF hM')).of_iso e))

end RegularRepresentation

variable [ConnectedSpace (PrimeSpectrum H₁)] (hH₁ : IsReductive k H₁)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {T : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hT : PreservesValuesAndColimits (representationFamily.proj X W)
    (automorphicFamily.proj k H₂ X) T)
  (hV : ∀ (V : FDComod.{u, u} k Hd) (F : (representationFamily X W : SSet.{u + 1}) _⦋0⦌),
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F → ∀ hM,
      grassmannianRestriction (n := 0) ((T ≫ (automorphicFamily k H₂ X).ι).app _ F) hM ∈
        zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂)))

include hHd hη hH₁ hT hV

/-- **Values at representations vanish off the lifts** when those at finite-dimensional ones with
one label do so on the Grassmannian. -/
theorem isZeroAtFields_of_representations
    (hp : (T ≫ (automorphicFamily k H₂ X).ι) ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H₂ X) (automorphicPoints.toAlgebras k H₂ X) =
        representationFamily.proj X W) {Y : FactorisationOperad.{u + 1}} (a : Fin Y.index.card)
    (v : (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y a)))
      ((colourCrystal hL₂ hH₂ Y a).app _ ((InfinityCat.fibreMap _ hp _).app _ v)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH₂
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH₂)
  have := hA.1
  have hR := isCoCartesianFibration_representationFamily X W
  have := hR.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H₂ X)
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hc := preservesSmallColimits_fibreMap_comp hT.choose rfl hp (hT.choose_spec.2 _)
    (preservesSmallColimits_automorphicFamily_ι hH₂ (nerveEquiv.symm (steps.{u + 1} 1)))
  obtain ⟨f, hf⟩ := exists_toRepresentations X W (isEquivalence_toAnimated k) hη.2.1.2.1
  obtain ⟨Γ, adj, -⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k)
    (pointSlice.toBase W (η.left.app _ (trivialTorsor k Hd))) (pointSlice.leftFibrations_points W _)
      (isAffineMorphism_trivialTorsor hη).1
  have hG : mapHo T ⋙ twistedIndex k H₂ X = indexFunctor (representationFamily.proj X W) :=
    (SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hT.choose)
  have hY : (twistedIndex k H₂ X).obj ((mapHo T).obj (HomotopyCategory.mk v.1)) = Y :=
    congrArg (nerveEquiv (C := FactorisationOperad.{u + 1}))
      ((vertex_mem_fibre_iff _ _ _).1 ((InfinityCat.fibreMap T hT.choose _).app _ v).2)
  have e := sheafClass_colourCrystal_eq hL₂ hH₂ (M := T.app _ v.1)
    (x := (InfinityCat.fibreMap _ hp _).app _ v) rfl hY a
  rw [isZeroAtFields_iff_vanishesAt]
  intro b hb hb'
  by_cases ha : (Y.colour a).isHecke = true
  · have hv := vanishesOff_of_generators (hφ := hφ) (hL₁ := hL₁) (hL₂ := hL₂) hH₁ hH₂ hA hG
      (hasLifts_indexFunctor hR) (fun _ _ g x => keepsAt_of_preservesValuesAndColimits hR hA hT g x)
      (𝒱 := (stepObjects X (toSkeleton (Γ.obj (𝟙_ _)))).inverseImage (mapHo (restrictToClasses f)))
      (fun w hw h => by
        obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective w
        have hM : (T.app _ w).1.1 =
            ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0)) :=
          ComposableArrows.ext₀ h
        have key := (mem_zeroCrystals_iff (M := hoObj _)).1
          (grassmannianRestriction_mem_of_stepObjects hφ hH₂ hHd hη hf adj hw hp hc hV hM)
        exact (vanishesOff_identity_iff hL₁ hL₂ hH₁ hH₂ hM h).2 fun c hc hc' => ⟨c, hc', ⟨𝟙 c⟩,
          (mem_zeroCrystals_iff (M := hoObj _)).2 fun y ⟨g⟩ => key y (pointsOff_of_hom g hc)⟩)
      (fun Z hZ y hy => exists_isStepCover_retract_representations hf hη.2.1.2.1
        (splitsProducts_trivialTorsor hHd hη adj) hZ hy) hY ha
    exact (congrArg (VanishesAt · b) e).mpr (hv.vanishesAt_chains hb hb')
  · exact absurd hb (not_mem_pointsOff_of_isHecke_eq_false hH₂ (Bool.eq_false_iff.2 ha)
      hb'.nontrivial)

end MainEquivalence

end

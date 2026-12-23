import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.HalfTwistedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleUnits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ExteriorModules

/-!
# Crystals keep couniversal arrows to half-twisted crystals

Let the sources of a Satake map act on half-twisted crystals on the stack of bundles.  For a compact
half-twisted crystal the action of crystals on the tuples of points keeps the couniversal arrows
from the values of colours to exterior products of half-twisted crystals with crystals.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_keptValue_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsTheory LanglandsTheory.ModuleLabels LanglandsSpectral
  SatakeTheory.ModuleFibre SatakeTheory.Tori InfinityCat.SymmetricMonoidalInfinityCategory SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {m : ℕ}

include hS hI hU hL hA in
/-- Words of crystals act on half-twisted crystals by exterior products, in the fibres of the
family of modules with new labels. -/
theorem nonempty_wordAction_hoFibre_iso
    (hcol : (pullback.fst _ _ ≫ pullback.snd _ S) ≫ representationFamily.proj X BG =
      plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours)
    (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X BG))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hC (m + 1) ≫ (fibre _ _).ι)
    {T} (hT : (qcohMonoidal hm ((squareRootGerbe L).prod
      (pointsStack X (Labels.{u} m))).deRham).IsTensorProduct T)
    {b : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : b ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
      (snd _ _ ≫ halfTwistedFst L _ ≫ (halfTwistedProd L _).ι) ≫ T) :
    Nonempty (hoPair _ _ ⋙ mapHo b ⋙ mapHo M ⋙ hoFibre (moduleColours_comp hcol) _ ≅
      wordAction hten
        ((mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ V) ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        (mapHo (halfTwistedFst L _) ⋙ mapHo M ⋙ hoFibre (moduleColours_comp hcol) _)) := by
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (moduleColours hcol ≫ relabelledProj (representationFamily.proj X BG))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)),
      M₁ ≫ (fibre _ _).ι = M ≫ (fibre _ _).ι := by
    rw [moduleColours_comp]
    exact ⟨M, rfl⟩
  have hE {K : SSet.{u + 1}} (f : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) :
      mapHo (f ≫ M₁) ⋙ fibreHoAt (relabelledProj _) (moduleColours hcol) (nerveEquiv.symm _) =
        mapHo f ⋙ mapHo M ⋙ hoFibre (moduleColours_comp hcol) _ := by
    rw [mapHo_comp, Functor.assoc, mapHo_comp_fibreHoAt_eq (moduleColours_comp hcol)
      ((IsPullback.of_hasPullback (plainProj (satakeFamily.proj hχ S))
        (nerveMap LabelledOperator.relabel)).paste_horiz
          (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
            (f := M) (by rw [reassoc_of% hM₁])]
    rfl
  rw [← hE, ← hE]
  exact nonempty_wordAction_crystals_iso hS hI hU hC hL hA hten ht hV
    (by rw [reassoc_of% hM₁]; exact hM) (halfTwistedFst_ι L _) hT hb

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))} {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- **Crystals keep couniversal arrows to exterior products** with half-twisted crystals. -/
theorem exists_keptValue_satakeFamily (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hLS : IsPerfectArtinStack (localSystems X BG))
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A)) {m : ℕ}
    (hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)))
    (hR : IsCoCartesianFibration (representationFamily.proj X BG))
    (hcol : (pullback.fst _ _ ≫ pullback.snd _ S) ≫ representationFamily.proj X BG =
      plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours)
    (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
      (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X BG))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X BG))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM' : InfinityCat.IsEquivalence M)
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hC (m + 1) ≫ (fibre _ _).ι) :
    let w := (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ V) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let τ := wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ x ∈ twistedExteriorCrystals L (pointsStack X (Labels.{u} m)), ∃ N n,
      (∀ N', KeepsCouniversal (Y.orbitHom hq hR hcol) hten hten' τ (w.obj N') n) ∧
        Nonempty (hten'.valueFiber (w.obj N) n ≅
          (mapHo M ⋙ hoFibre (moduleColours_comp hcol) _).obj (hoObj x)) := by
  intro w τ x hx
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hG
  have hAut := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨_, _, Φ, hΦ, ⟨e₀⟩, ⟨β⟩⟩ :=
    exists_crystalColours Y.toColourEmbedding hten ht hV hJ hη hGd hLS
  -- the modules
  let T := pointsStack X (Labels.{u} m)
  let Z := ((squareRootGerbe L).prod T).deRham
  let E : hoFunctor.obj (halfTwistedProd L T : SSet.{u + 1}) ⥤
    (mapHo (moduleColours hcol) ⋙ indexFunctor (relabelledProj _)).Fiber _ :=
      mapHo M ⋙ hoFibre (moduleColours_comp hcol) _
  have : E.IsEquivalence := by
    have hM₀ : IsCoCartesianFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel)) := .of_isPullback (.of_hasPullback _ _) hq
    have := hM₀.1
    have := quasicategory_of_innerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel))
    have := hM'.1
    have := hM'.2.1
    have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM'
    exact inferInstanceAs (mapHo M ⋙ hoFibre (moduleColours_comp hcol) _).IsEquivalence
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwisted L).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwisted L).ι).toFunctor.Faithful := by
    have := quasicategory_qcoh (squareRootGerbe L).deRham
    exact OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwistedProd L T).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwistedProd L T).ι).toFunctor.Faithful := by
    have := quasicategory_qcoh Z
    exact OneLabel.full_faithful_fullSubcomplex_ι _
  -- the exterior products
  obtain ⟨P, hP⟩ := Operators.exists_tensorProduct (qcohMonoidal hm Z)
  obtain ⟨b, hb, hb'⟩ := exists_exteriorPairs hP
  obtain ⟨γ⟩ : Nonempty (hoPair _ _ ⋙ mapHo b ⋙ E ≅
      wordAction hten' w (mapHo (halfTwistedFst L T) ⋙ E)) :=
    nonempty_wordAction_hoFibre_iso hS hI hU hC hL hAut hcol hten' ht hV hM hP hb
  obtain ⟨j⟩ := nonempty_orbit_unit_iso hS hU hC hL hAut hi Y hq hR hcol hJ hM
  obtain ⟨Ψ, hΨ, ⟨hΨ'⟩⟩ := exists_isLeftAdjoint_halfTwisted (hm := hm) hG A
  have hy := factorsFiniteSums_hoToColours (hm := hm) (isCardinalCompact_of_halfTwisted hA)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have key := keepsCouniversal_of_exteriorProducts (Y.orbitHom hq hR hcol) hten hten'
    (isIso_lift_bundlePart X (squareRootGerbe L) (Labels.{u} m)) (u₀ := w)
    (fun h N => isColocal_whiskerRight_reductive hη hGd hLS h N) e₀ β (halfTwistedFst_ι L T)
    (M := E) hP hb γ (y := hoObj A) hy j hΨ'
  obtain ⟨N, B, ⟨a⟩⟩ := hb' x hx
  exact ⟨hoObj N, E.obj (hoObj ((halfTwistedFst L T).app _ B)), fun N' => key N' (hoObj B),
    ⟨(γ.app (hoObj N, hoObj B)).symm ≪≫ E.mapIso a⟩⟩

end SatakeTheory.CoarseFunctor

import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PairWords

/-!
# Words of crystals act on half-twisted crystals

A crystal on the tuples of points, as a Hecke colour, acts on the pullback of a half-twisted crystal
from the stack of bundles by the exterior product, naturally in both.  So do the words that these
crystals give beside a module with labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.isAction_exteriorCrystals`: the action of the crystals.
* `SatakeTheory.CoarseFunctor.nonempty_wordAction_crystals_iso`: the action of their words.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory SegalAction
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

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
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {m : ℕ}

include hI hU hG hL hA in
/-- **Crystals on the tuples of points act by exterior products** on half-twisted crystals that come
from those without labels. -/
theorem isAction_exteriorCrystals {K : SSet.{u + 1}}
    {N N' : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    {N₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1})}
    (hN : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) N₀
      (N ≫ crystalsToFibre hG (m + 1)))
    {T} (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T)
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})}
    (hN' : N' ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (N ≫ (halfTwistedProd L _).ι) ≫ T) :
    IsAction χ hχ id ((V ≫ underlyingPullback (spreadProj X BG (Labels.{u} m))) ≫
      fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
        (N ≫ crystalsToFibre hG (m + 1)) (N' ≫ crystalsToFibre hG (m + 1)) := by
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} m)))
  have hV := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO hT').comp_left
    (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} m)))
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at hV
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT' hV
  rw [← actingTuple_eq_tuplePart] at hN'
  obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair hT
    ((congrArg (AreNaturallyEquivalent _) hN').mpr (areNaturallyEquivalent_refl _))
  exact (isAction_structureSheaf hS hU hG hL hA hN hO).tensor_base hS hI hG hL hA
    ht.isTensorOfSheaves hN hu

include hS hI hU hL hA in
/-- **Words of crystals on the tuples of points act by exterior products** on the pullbacks of
half-twisted crystals on the stack of bundles. -/
theorem nonempty_wordAction_crystals_iso
    {hcol : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
      pullback.snd _ S) ≫ representationFamily.proj X BG =
        plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours}
    (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {P : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X BG))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    -- the modules
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (moduleColours hcol ≫ relabelledProj (representationFamily.proj X BG))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι)
    -- pullbacks and exterior products
    {J : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hJ : J ≫ (halfTwistedProd L _).ι =
      (halfTwisted L).ι ≫ underlyingPullback (bundlePart X (squareRootGerbe L) (Labels.{u} m)))
    {T} (hT : (qcohMonoidal hq ((squareRootGerbe L).prod
      (pointsStack X (Labels.{u} m))).deRham).IsTensorProduct T)
    {b : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : b ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
      (snd _ _ ≫ J ≫ (halfTwistedProd L _).ι) ≫ T) :
    let p := relabelledProj (representationFamily.proj X BG)
    let o := nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m)
    Nonempty (hoPair _ _ ⋙ mapHo (b ≫ M) ⋙ fibreHoAt p (moduleColours hcol) o ≅
      wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hten
        ((mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ P) ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        (mapHo (J ≫ M) ⋙ fibreHoAt p (moduleColours hcol) o)) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := quasicategory_qcoh (tuplesDeRham X (Labels.{u} m))
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := by
    have := quasicategory_qcoh (squareRootGerbe L).deRham
    exact InfinityCat.quasicategory_fullSubcomplex _
  -- the modules as objects over the sources
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_moduleColours hcol)
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have hE {K : SSet.{u + 1}} (N : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) :
      (N ≫ M ≫ e.hom) ≫ forgetSource hχ S _ = N ≫ crystalsToFibre hG (m + 1) := by
    refine (Category.assoc _ _ _).trans (congrArg (N ≫ ·) ((cancel_mono (fibre _ _).ι).1 ?_))
    rw [Category.assoc, Category.assoc, forgetSource_ι, reassoc_of% he]
    exact hM
  have hι {K : SSet.{u + 1}} (N : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) :
      (N ≫ M) ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        (N ≫ M ≫ e.hom) ≫ (fibre _ _).ι := by
    simp only [Category.assoc, he]
  have hJ₀ : J = halfTwistedFst L (pointsStack X (Labels.{u} m)) :=
    (cancel_mono (halfTwistedProd L _).ι).1 (hJ.trans (Subcomplex.lift_ι _ _).symm)
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  refine nonempty_wordAction_iso_of_isPair (hcol := satakeFamily_colours_proj hχ hS) hQ
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG)
    (LanglandsTheory.identifiesFibre_satakeFamily hχ hS hG hL hA
      (identifiesFibre_forgetColours hG hL hA (wholeObj m) (m + 1))) hten ht
    (v := underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ fromSpreadSheaves X BG m)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hP).trans (Category.assoc _ _ _).symm))
    (hι J) (hι b) fun g hg => carries_of_forgetSource hS hG hL hA rfl ?_
  have hg' : IsColoured χ hχ ((fst _ _ ≫ underlyingPullback (spreadProj X BG (Labels.{u} m))) ≫
      fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
        ((snd _ _ ≫ J) ≫ crystalsToFibre hG (m + 1)) (g ≫ forgetSource hχ S _) := by
    refine ⟨?_, (congrArg (Carries _ _ _) ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
      (hE (snd _ _ ≫ J)))).mp (hg.2.map rfl hfst)⟩
    have e := hg.1.comp_right (fibreMap S hS.choose _)
    rw [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at e
    simpa only [Category.assoc] using e
  rw [hE]
  exact (isAction_exteriorCrystals hS hI hU hG hL hA (N := snd _ _ ≫ J)
    (hJ₀ ▸ (carries_halfTwistedFst (L := L) hG hA (m := 0) (n := m + 1)
      (relabelModule _ Fin.elim0)).precomp (snd _ _)) hT
    (hb.trans (by rw [Category.assoc]))).carries hG hL hA hg'

end SatakeTheory.CoarseFunctor

end

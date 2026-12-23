import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.Detection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.DiagonalEdges
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RestrictValues

/-!
# Half-twisted crystals on bundles with new labels

The modules of the family over the sources of a Satake map are the half-twisted crystals on bundles
with tuples of points.  So the pullback of modules without labels to new labels is the pullback of
half-twisted crystals to bundles with a tuple of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_labelledCrystals`: modules with labels.
* `SatakeTheory.CoarseFunctor.exists_newModuleCrystals`: the pullback to new labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hi in
/-- Half-twisted crystals on bundles as objects over the module without labels. -/
theorem exists_moduleIso :
    ∃ e : (fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ≅
        fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)),
      e.hom ≫ (fibre _ _).ι = (fibre _ _).ι ≫ pullback.fst _ _ ∧
      i ≫ e.hom ≫ forgetSource hχ S _ = halfTwistedFst L _ ≫ crystalsToFibre hG 0 := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  refine ⟨e, he, (cancel_mono (fibre _ _).ι).1 ?_⟩
  have h : e.hom ≫ forgetSource hχ S _ ≫ (fibre _ _).ι =
      (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S := by
    rw [forgetSource_ι, reassoc_of% he]
  rw [Category.assoc, Category.assoc, h, hi, halfTwistedFst_crystalsToFibre]

include hS hL hA hi in
/-- **Modules with labels** over the sources of a Satake map are half-twisted crystals on bundles
with tuples of points, and modules without labels are carried to the pullbacks of these crystals. -/
theorem exists_labelledCrystals :
    ∃ D : ∀ n, (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n)),
      (∀ n, IsEquivalence (D n) ∧ D n ≫ forgetSource hχ S _ = crystalsToFibre hG n) ∧
      i ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (halfTwistedFst L _ ≫ D 0) ≫ (fibre _ _).ι ∧
      ∀ n f, Carries (satakeFamily.proj hχ S) f (halfTwistedFst L _ ≫ D 0)
        (halfTwistedFst L _ ≫ D n) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hQ.1
  have hf n := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject.{u + 1} n) rfl
  choose D hD hD' using fun n => exists_isEquivalence_comp_eq (hf n)
    (isEquivalence_crystalsToFibre hG n)
  refine ⟨D, fun n => ⟨hD n, hD' n⟩, ?_, fun n f => ?_⟩
  · obtain ⟨e, he, hie⟩ := exists_moduleIso hG hi
    have := hf 0
    rw [← he, ← Category.assoc]
    exact congrArg (· ≫ _) ((cancel_mono (forgetSource hχ S _)).1 ((Category.assoc _ _ _).trans
      (hie.trans ((congrArg (_ ≫ ·) (hD' 0)).symm.trans (Category.assoc _ _ _).symm))))
  · obtain ⟨b, hb⟩ := exists_carries hQ f (halfTwistedFst L _ ≫ D 0)
    refine hb.of_target (areNaturallyEquivalent_of_comp_isIso (hf n) ?_)
    have h := hb.map (q := globalAutomorphicFamily.proj χ hχ) rfl
      (isCoCartesianEdge_fst_satakeFamily hS hG hL hA)
    rw [Category.assoc, hD'] at h ⊢
    exact h.unique hA (carries_halfTwistedFst hG hA f)

include hS hL hA hi in
/-- **The pullback of modules without labels to new labels** is the pullback of half-twisted
crystals to bundles with a tuple of points. -/
theorem exists_newModuleCrystals {R : SSet.{u + 1}} {r : R ⟶ nerve FactorisationOperad.{u + 1}}
    {col : plainPart (satakeFamily.proj hχ S) ⟶ R}
    (Y : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) r col) (m : ℕ) :
    ∃ M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶ fibre
        (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (Tori.newLabels m)),
      IsEquivalence M ∧
      M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι ∧
      AreNaturallyEquivalent
        (i ≫ SectionFamily.pairValue (Tori.newLabels m) Y.restrict Y.restrict_comp)
        (halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ M) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  obtain ⟨D, hD, hi', hc⟩ := exists_labelledCrystals hS hG hL hA hi
  have hι n : D n ≫ (fibre _ _).ι ≫ pullback.fst _ S = crystalsToFibre hG n ≫ (fibre _ _).ι :=
    ((congrArg (D n ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ _) (hD n).2)
  obtain ⟨M, hM, hMD⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩ : LabelledOperator.{u + 1}) (hD (m + 1)).1
  exact ⟨M, hM, (congrArg (· ≫ pullback.fst _ S) hMD).trans ((Category.assoc _ _ _).trans (hι _)),
    Y.areNaturallyEquivalent_pairValue (T := ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩) hQ rfl
      hi' ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMD).trans (Category.assoc _ _ _).symm))
      (hc _ _)⟩

end SatakeTheory.CoarseFunctor

end

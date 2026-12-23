import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SameSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalDegrees
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Sections of crystals over the charts of a cover read their degrees

The sections of a crystal over an affine chart, the maps from the structure sheaf of the chart to
its pullback, vanish in a degree exactly when the value at the chart has no homology there.  So the
sections over the charts of a cover read the degrees of the t-structure of crystals.

## Main results

* `SatakeTheory.CoarseFunctor.chartsVanish_iff_of_cover`: the charts of a cover see the homology at
  all smooth charts.
* `SatakeTheory.CoarseFunctor.readsDegrees_chartSections`: the sections read the degrees.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The sections of sheaves on `Z` over a chart `c`. -/
abbrev chartSections {U Z : Prestack k} (c : U ⟶ Z) :
    StableHomotopy (isStableCategory_qcoh Z) ⥤ AddCommGrpCat :=
  StableHomotopy.map _ (isStableCategory_qcoh U) (underlyingPullback c) ⋙
    preadditiveCoyoneda.obj (op (hoObj (structureSheaf U)))

/-- The sections over a chart vanish in a degree when the value at the chart has no homology
there. -/
theorem isZero_chartSections_iff {U Z : Prestack k} (c : U ⟶ Z)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (X : StableHomotopy (isStableCategory_qcoh Z)) (m : ℤ) :
    IsZero ((chartSections c).obj (X⟦m⟧)) ↔
      ∀ a, ((valueTuple Z X.as.as ((dgPointsMap c).app _ y)).obj a).toDGModule.HomologyVanishes
        (-m) := by
  let F' : (QCoh Z : SSet.{u + 1}) _⦋0⦌ := (X⟦m⟧).as.as
  have hF : IsShift (QCoh Z : SSet.{u + 1}) m X.as.as F' :=
    let _ := suspensionHasShift (isStableCategory_qcoh Z)
    (isShift_iff (suspensionShiftIso (isStableCategory_qcoh Z)) (isStableCategory_qcoh Z) m _ _).2
      ⟨Iso.refl _⟩
  have h := homologyVanishes_valueTuple_iff_of_isShift hF ((dgPointsMap c).app _ y) 0
  rw [zero_sub] at h
  rw [← h, ← valueTuple_pullback, ← subsingleton_structureSheaf_hom_iff hy]
  exact ⟨fun h => AddCommGrpCat.subsingleton_of_isZero h, fun h =>
    @AddCommGrpCat.isZero_of_subsingleton _ h⟩

/-- The values at the charts of a cover see the homology at all smooth charts. -/
theorem chartsVanish_iff_of_cover (X : (smoothSeparatedFiniteType k).FullSubcategory)
    {J : Type*} {p : J → ReductionPoint X.obj} (hp : ∀ j, Algebra.Smooth k (p j).1.obj)
    (hp' : ∀ j, IsOpenImmersion (p j).2.left) (hcov : ∀ x, ∃ j, x ∈ Set.range (p j).2.left)
    (F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ChartsVanish F n ↔ ∀ j, ∀ a, ((valueTuple (schemePrestack X.obj).deRham F
      (dgPoint ((ofReductionPoint X.obj).obj (p j)))).obj a).toDGModule.HomologyVanishes n := by
  refine ⟨fun h j => h (p j) (hp j) (hp' j), fun h => ?_⟩
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨L, hloc, hL⟩ := exists_crystalLocalisation X (isEquivalence_toAnimated k)
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison X hL hloc
  have : E.IsEquivalence := hE.isEquivalence
  let e : E.obj (E.objPreimage (hoObj F)) ≅ hoObj F := E.objObjPreimageIso (hoObj F)
  refine (hE.chartsVanish_iff e n).2 (SmoothCrystals.isZero_of_openSections
    (W := fun j => (p j).2.left.opensRange) (fun j => isAffineOpen_range_chart (p j)) hcov
      fun j => (hE.homologyVanishes_iff e (hp j) (hp' j) _ rfl n).1 (h j))

/-- **Sections over the charts of a cover read the degrees of crystals.** -/
theorem readsDegrees_chartSections (X : (smoothSeparatedFiniteType k).FullSubcategory)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham))}
    (ht : ∀ F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌,
      (t.le 0 (hoObj F) ↔ ∀ n < 0, ChartsVanish F n) ∧
      (t.ge 1 (hoObj F) ↔ ∀ n, 0 ≤ n → ChartsVanish F n))
    {J : Type*} {p : J → ReductionPoint X.obj} (hp : ∀ j, Algebra.Smooth k (p j).1.obj)
    (hp' : ∀ j, IsOpenImmersion (p j).2.left) (hcov : ∀ x, ∃ j, x ∈ Set.range (p j).2.left)
    {U : J → Prestack k} {y : ∀ j, (dgPoints (U j) : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ j, IsStronglyInitial (y j)) (c : ∀ j, U j ⟶ (schemePrestack X.obj).deRham)
    (hc : ∀ j, (dgPointsMap (c j)).app _ (y j) = dgPoint ((ofReductionPoint X.obj).obj (p j))) :
    ReadsDegrees t fun j => chartSections (c j) := by
  have key (F : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)) (n : ℤ) :
      ChartsVanish F.as.as n ↔ ∀ j, IsZero ((chartSections (c j)).obj (F⟦-n⟧)) := by
    refine (chartsVanish_iff_of_cover X hp hp' hcov _ _).trans (forall_congr' fun j => ?_)
    rw [isZero_chartSections_iff _ (hy j), hc, neg_neg]
  refine ⟨fun F => (ht F.as.as).1.trans ⟨fun h j m hm => ?_, fun h n hn => ?_⟩, fun F => ?_⟩
  · have h' := (key F (-m)).1 (h _ (by lia)) j
    rwa [neg_neg] at h'
  · exact (key F n).2 fun j => h j _ (by lia)
  · have h₁ : t.ge 0 F ↔ t.ge 1 (F⟦(-1 : ℤ)⟧) := by
      refine ⟨fun h => t.ge_shift 0 (-1) 1 (by lia) _ h, fun h => ?_⟩
      have : t.IsGE (F⟦(-1 : ℤ)⟧) 1 := ⟨h⟩
      exact (t.isGE_of_shift F 0 (-1) 1).ge
    have e (j) {m n : ℤ} (h : -1 + m = n) : (chartSections (c j)).obj (F⟦n⟧) ≅
        (chartSections (c j)).obj (F⟦(-1 : ℤ)⟧⟦m⟧) :=
      (chartSections (c j)).mapIso ((shiftFunctorAdd' _ (-1) m n h).app F)
    refine h₁.trans ((ht (F⟦(-1 : ℤ)⟧).as.as).2.trans ⟨fun h j m hm => ?_, fun h n hn => ?_⟩)
    · exact ((key _ (-1 - m)).1 (h _ (by lia)) j).of_iso (e j (by lia))
    · exact (key _ n).2 fun j => (h j (-1 - n) (by lia)).of_iso (e j (by lia)).symm

end SatakeTheory.CoarseFunctor

end

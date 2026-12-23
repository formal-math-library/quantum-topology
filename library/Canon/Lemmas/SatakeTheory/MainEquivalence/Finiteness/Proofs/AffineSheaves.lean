import Canon.Lemmas.CategoryTheory.Triangulated.AlmostCompact
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AtlasBound

/-!
# Sheaves on affine prestacks

On a prestack with a strongly initial dg point the maps from the shifts of the unit to a sheaf
vanish exactly when the homology of its value does.  So the unit is a compact generator without maps
from its desuspensions, and maps from high to low degrees are zero.

## Main results

* `SatakeTheory.forall_unit_shift_hom_eq_zero_iff`: homology at the point.
* `SatakeTheory.isZero_of_forall_unit_shift_hom_eq_zero`: the unit generates.
* `SatakeTheory.hom_eq_zero_of_unit_shift`: maps from high to low degrees.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.DerivedFoundations (exists_isShift)

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours isTriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Shifts of sheaves are shifts in the monoidal homotopy category. -/
theorem nonempty_shift_hoToColours_iso {Y : Prestack k} {n : ℤ}
    {F K : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsShift (QCoh Y : SSet.{u + 1}) n F K) :
    Nonempty (((hoToColours hm Y).obj (hoObj F))⟦n⟧ ≅ (hoToColours hm Y).obj (hoObj K)) := by
  let E := hoToColours hm Y
  let : E.CommShift ℤ := (chosenColours hm Y).commShift
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm Y) (isStableCategory_qcoh Y) n _ K).1 h
  exact ⟨((E.commShiftIso n).app _).symm ≪≫ E.mapIso i⟩

variable {S : Prestack k} {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}

/-- **Maps from the shifts of the unit** to a sheaf on an affine prestack vanish exactly when the
homology of its value does. -/
theorem forall_unit_shift_hom_eq_zero_iff (hy : IsStronglyInitial y)
    {M : (QCoh S : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    (∀ f : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ (hoToColours hm S).obj (hoObj M), f = 0) ↔
      ∀ a, ((valueTuple S M y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨K, hK⟩ := exists_isShift (isStableCategory_qcoh S) n (structureSheaf S)
  have hs := (hK K).2 ⟨Iso.refl _⟩
  refine Iff.trans ?_ (subsingleton_hom_iff_homologyVanishes hy hs)
  let E := hoToColours hm S
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm S)
  obtain ⟨e⟩ : Nonempty (E.obj (hoObj (structureSheaf S)) ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    (C := qcohMonoidal hm S) ((isUnitVertex_structureSheaf S).isUnitObject
      (isSymmetricMonoidal_qcohProj hm S))
  obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) hs
  let j : E.obj (hoObj K) ≅ (𝟙_ (ColoursQCoh hm S))⟦n⟧ := i.symm ≪≫ (shiftFunctor _ n).mapIso e
  have h : Subsingleton (hoObj K ⟶ hoObj M) ↔
      Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ E.obj (hoObj M)) :=
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.subsingleton_congr.trans
      (j.homCongr (Iso.refl _)).subsingleton_congr
  exact Iff.trans ⟨fun h => ⟨fun f g => (h f).trans (h g).symm⟩,
    fun h f => h.elim f 0⟩ h.symm

/-- Maps from the shifts of the unit of an affine prestack to the pullback of a sheaf. -/
theorem forall_unit_shift_hom_pullback_eq_zero_iff (hy : IsStronglyInitial y) {Y : Prestack k}
    (f : S ⟶ Y) {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {n : ℤ} :
    (∀ g : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶
        (pullbackColourMap hm f).obj ((hoToColours hm Y).obj (hoObj M)), g = 0) ↔
      ∀ a, ((valueTuple Y M ((dgPointsMap f).app _ y)).obj a).toDGModule.HomologyVanishes n := by
  let e : hoToColours hm Y ⋙ pullbackColourMap hm f ≅ sheafPullback f ⋙ hoToColours hm S :=
    underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm S)
      (isSymMonFunctor_pullback hm f)
  rw [← valueTuple_pullback]
  refine Iff.trans ?_ (forall_unit_shift_hom_eq_zero_iff (hm := hm) hy)
  exact ⟨fun h g => (cancel_mono (e.inv.app (hoObj M))).1 ((h _).trans zero_comp.symm),
    fun h g => (cancel_mono (e.hom.app (hoObj M))).1 ((h _).trans zero_comp.symm)⟩

/-- **The shifts of the unit generate** the sheaves on an affine prestack. -/
theorem isZero_of_forall_unit_shift_hom_eq_zero (hy : IsStronglyInitial y)
    {X : ColoursQCoh hm S} (h : ∀ (n : ℤ) (f : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ X), f = 0) :
    IsZero X := by
  let E := hoToColours hm S
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm S)
  let M : (QCoh S : SSet.{u + 1}) _⦋0⦌ := (E.objPreimage X).as.as
  let e : E.obj (hoObj M) ≅ X := E.objObjPreimageIso X
  have hM (a) (n : ℤ) : ((valueTuple S M y).obj a).toDGModule.HomologyVanishes n :=
    (forall_unit_shift_hom_eq_zero_iff (hm := hm) hy).1
      (fun f => (cancel_mono e.hom).1 ((h n _).trans zero_comp.symm)) a
  have := (isStableCategory_qcoh S).quasicategory
  have := (isStableCategory_underlying_modProj (k := k)
    (v := (dgPoints.algebra S).app _ y)).quasicategory
  let V := (hoFunctor.map (underlyingEvaluation S y)).toFunctor
  have : V.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_of_isStronglyInitial S hy)
  have hV : IsZero (V.obj (hoObj M)) :=
    InfinityCat.isZero_hoObj (isZeroVertex_of_forall_homologyVanishes
      (x := (underlyingEvaluation S y).app _ M) hM)
  exact (E.map_isZero (IsZero.of_full_of_faithful_of_isZero V _ hV)).of_iso e.symm

/-- The unit of an affine prestack is compact. -/
theorem factorsFiniteSums_unit (hy : IsStronglyInitial y) :
    factorsFiniteSums.{u} (ColoursQCoh hm S) (𝟙_ _) :=
  factorsFiniteSums_of_exactPairing (isPerfectArtinStack_of_isStronglyInitial hy) (𝟙_ _) (𝟙_ _)

/-- There are no maps from the desuspensions of the unit of an affine prestack to the unit. -/
theorem unit_shift_hom_unit_eq_zero (hy : IsStronglyInitial y) {n : ℤ} (hn : n < 0)
    (f : (𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ _) : f = 0 := by
  obtain ⟨e⟩ : Nonempty ((hoToColours hm S).obj (hoObj (structureSheaf S)) ≅ 𝟙_ _) :=
    nonempty_objColour_iso_unit (C := qcohMonoidal hm S)
      ((isUnitVertex_structureSheaf S).isUnitObject (isSymmetricMonoidal_qcohProj hm S))
  exact (cancel_mono e.inv).1 (((forall_unit_shift_hom_eq_zero_iff hy).2
    (fun a => (isLineBundle_structureSheaf S).1 y a n hn) _).trans zero_comp.symm)

/-- **Maps from high to low degrees** between sheaves on an affine prestack are zero. -/
theorem hom_eq_zero_of_unit_shift (hy : IsStronglyInitial y) {X N : ColoursQCoh hm S} {l : ℤ}
    (hX : ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm S))⟦m⟧ ⟶ X, f = 0)
    (hN : ∀ m ≥ l, ∀ f : (𝟙_ (ColoursQCoh hm S))⟦m⟧ ⟶ N, f = 0) (f : X ⟶ N) : f = 0 :=
  have := locallySmallColours hm (isPerfectArtinStack_of_isStronglyInitial hy)
  eq_zero_of_degrees (factorsFiniteSums_unit hy)
    (fun _ => isZero_of_forall_unit_shift_hom_eq_zero hy)
    (fun _ => unit_shift_hom_unit_eq_zero hy) hX hN f

end SatakeTheory

end

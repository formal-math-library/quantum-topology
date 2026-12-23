import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.UnitGeneration

/-!
# The structure sheaf of an affine scheme detects zero

Main result: `SatakeTheory.MainEquivalence.isZero_of_forall_unit_hom`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh
  additive_shift_hoQCoh pretriangulated_hoQCoh preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

/-- Maps to shifts are maps from shifts. -/
theorem subsingleton_hom_shift_of_neg {C : Type*} [Category* C] [HasShift C ℤ] {X Y : C} {m : ℤ}
    (h : Subsingleton (X⟦-m⟧ ⟶ Y)) : Subsingleton (X ⟶ Y⟦m⟧) :=
  ((shiftEquiv' C (-m) m (neg_add_cancel m)).toAdjunction.homEquiv X Y).subsingleton_congr.1 h

/-- **The structure sheaf of an affine scheme detects zero.** -/
theorem isZero_of_forall_unit_hom {y : Y.points _⦋0⦌} (hy : IsStronglyInitial y)
    {X : ColoursQCoh hm Y} (hX : ∀ (m : ℤ) (f : 𝟙_ _ ⟶ X⟦m⟧), f = 0) : IsZero X := by
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k) ⟨y, hy⟩
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ c = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  obtain ⟨o⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
      (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))
  refine (L.map_isZero ?_).of_iso (L.asEquivalence.counitIso.app X).symm
  refine @isZero_of_forall_hom_structureSheaf _ _ _ _ _ _ (preadditive_hoQCoh hm Y) hc hR _
    fun n y hy f => ?_
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm Y)
    (isStableCategory_underlyingSSet_qcohMonoidal hm Y) n _ y).1 hy
  have h : Subsingleton ((𝟙_ (ColoursQCoh hm Y))⟦n⟧ ⟶ X) :=
    ((shiftEquiv' _ n (-n) (add_neg_cancel n)).toAdjunction.homEquiv _ X).subsingleton_congr.2
      ⟨fun a b => (hX (-n) a).trans (hX (-n) b).symm⟩
  let e : L.obj (hoObj y) ≅ (𝟙_ _)⟦n⟧ :=
    L.mapIso i.symm ≪≫ (L.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso o
  refine L.map_injective ?_
  refine (cancel_mono (L.asEquivalence.counitIso.app X).hom).1 ((cancel_epi e.inv).1 (h.elim _ _))

end SatakeTheory.MainEquivalence

end

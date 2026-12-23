import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClosedPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances

/-!
# No classes of positive degree on affine prestacks

On a prestack with a strongly initial point the unit has no maps to its positive shifts, algebras
being connective, and the closed point of an affine prestack over a derived point has such a
point.

See more: Lurie, *Higher algebra*, Proposition 7.1.1.13.

## Main results

* `LanglandsSpectral.RankOne.eq_zero_of_hom_unit_shift`
* `LanglandsSpectral.RankOne.DerivedPoint.exists_isStronglyInitial_closedPoint`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne SatakeTheory.RankOne.LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The unit has no maps to its positive shifts** on an affine prestack. -/
theorem eq_zero_of_hom_unit_shift {Y : Prestack k}
    (hY : ∃ y : Y.points _⦋0⦌, IsStronglyInitial y) {n : ℤ} (hn : 0 < n)
    (f : 𝟙_ (ColoursQCoh hm Y) ⟶ (𝟙_ (ColoursQCoh hm Y))⟦n⟧) : f = 0 := by
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_dgPoints_of_point
      (isEquivalence_toAnimated (k := k)) hY
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ c = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let := (chosenColours hm Y).commShift
  rw [← cancel_epi ((shiftFunctorZero (ColoursQCoh hm Y) ℤ).hom.app (𝟙_ _)), comp_zero]
  refine eq_zero_of_hom_unit_shift_shift (hoToColours hm Y) rfl (suspensionHoQCoh hm Y) hc hR
    ?_ _
  rw [show (0 : ℤ) + -n = -n from zero_add _]
  intro z hz
  have h := hz.1
  rw [IsSemifree.deg_eq_bot R.2 (-n) (by omega)] at h
  simp at h
  exact h.symm ▸ zero_mem _

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W : Prestack k} (v : W ⟶ O)

/-- The closed point of a prestack with a strongly initial point has one. -/
theorem exists_isStronglyInitial_closedPoint {w : W.points _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ y : (D.closedPoint v).points _⦋0⦌, IsStronglyInitial y := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base W
  exact (exists_isStronglyInitial_iff_of_iso
    (asIso (pullback.snd (𝟙 W.points) (Hom.points (D.incl v))))).1
      ((D.isAffineMorphism_incl v).exists_isStronglyInitial_pullback
        (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) hw)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end

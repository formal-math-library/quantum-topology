import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertCones
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertLiftNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverNerve

/-!
# Inert maps are initial among the maps from discs into partial grids

For discs of a positive dimension, the arrows from discs into partial grids whose maps of pointed
sets are inert are right anodyne among all of them. Over each partial grid `Y` the inert arrows are
modelled by the lifts of aligned discs, whose cones of families model all arrows over `Y`.

## Main results

* `Canon.PartialGrid.rightAnodyne_inertSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace Canon.PartialGrid

open coherentNerve

variable {n : ℕ} (m : SegalGamma) (Y : PartialGrid n)

theorem liftCone_mem_inertSlice {L : SimplexCategoryᵒᵖ} (z : (liftChains m Y).obj L) :
    ((liftCone m Y).app L z).1.1 ∈ (inertSlice n m).obj L := by
  intro i
  show SegalGamma.IsInert ((pointedChain ((liftCone m Y).app L z).1.1).obj i).unop.hom
  rw [pointedChain_liftCone]
  exact ((hullLift m Y).obj (z.1.1.obj i).unop).property

/-- The cones of families through lifts, among the inert arrows. -/
noncomputable def inertCone : liftChains m Y ⟶ inertUnder m Y :=
  SSet.Subcomplex.lift
    (CartesianMonoidalCategory.lift
      (SSet.Subcomplex.lift (liftCone m Y ≫ SSet.Subcomplex.ι _ ≫ fst _ _) (by
        rintro L - ⟨z, rfl⟩
        exact liftCone_mem_inertSlice m Y z))
      (liftCone m Y ≫ SSet.Subcomplex.ι _ ≫ snd _ _)) (by
    rintro L - ⟨z, rfl⟩
    exact ((liftCone m Y).app L z).2)

theorem inertCone_toLiftNerve : inertCone m Y ≫ toLiftNerve m Y =
    (SSet.mappingSimplex (liftFamily (hullLift m Y))).ι ≫ fst _ _ ≫
      nerveMap (hullLift m Y).op :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    have e : ((inertCone m Y ≫ toLiftNerve m Y).app L) z =
        (toLiftNerve m Y).app L ((inertCone m Y).app L z) := rfl
    rw [e]
    refine liftNerve_ext m Y ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (toLiftNerve_under (m := m) (Y := Y)) L) ((inertCone m Y).app L z) :)
    · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (toLiftNerve_pointed (m := m) (Y := Y)) L) ((inertCone m Y).app L z) :).trans ?_)
      exact pointedChain_liftCone m Y z

/-- **The inert arrows are right anodyne among all arrows from discs into partial grids.** -/
theorem rightAnodyne_inertSlice (hn : n ≠ 0) : SSet.rightAnodyne (inertSlice n m).ι := by
  refine SSet.underNerve.rightAnodyne_of_isWeakEquivalence_baseChange (p := gridSliceBase n m)
    (isRightFibration_sliceAlong (toLittleDiscs n).op (discsVertex n m)) _ fun l ↦ ?_
  have h₁ : IsWeakEquivalence (inertCone m l.unop) := by
    refine (IsWeakEquivalence.comp_iff_left
      (isWeakEquivalence_toLiftNerve (m := m) (Y := l.unop))).1 ?_
    rw [inertCone_toLiftNerve, ← Category.assoc]
    exact (isWeakEquivalence_liftFamily_fst (isHullLift_hullLift l.unop)).comp
      isWeakEquivalence_nerveMap_hullLift_op
  refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
  exact isWeakEquivalence_liftCone m l.unop hn

end Canon.PartialGrid

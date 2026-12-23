import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CentreGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftForget
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftModel

/-!
# Cones of families through lifts of aligned discs

The chains of aligned discs over a partial grid `Y`, each with a family into `Y` factoring through
their lifts, have cones in the arrows from discs into partial grids over `Y`. They model all of
these, and their pointed maps are the inert ones of the lifts.

## Main definitions

* `Canon.PartialGrid.liftCone`

## Main results

* `Canon.PartialGrid.isWeakEquivalence_liftCone`
* `Canon.PartialGrid.pointedChain_liftCone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace Canon.PartialGrid

open coherentNerve

variable {n : ℕ} {m : SegalGamma} {k : SimplexCategoryᵒᵖ}

/-- The pointed map at a vertex of a cone is that of its family there. -/
theorem pointedMap_toSliceAlong (d : ConeData (toLittleDiscs n).op (discsVertex n m) k)
    (i : Fin (k.unop.len + 1)) :
    pointedMap d.toSliceAlong i ≍ RectilinearFamily.map (d.arrow i) := by
  have h₀ : ∀ d : ConeData (toLittleDiscs n).op (discsVertex n m) (op ⦋0⦌),
      pointedMap d.toSliceAlong 0 = RectilinearFamily.map (d.arrow 0) := fun d ↦ by
    refine Quiver.Hom.op_inj ?_
    show eqToHom _ ≫ (gammaChain d.toSliceAlong).map (homOfLE _) ≫ eqToHom _ = _
    refine eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_)
    exact heq_of_eq rfl
  let g : k ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ k.unop i).op
  have key : ∀ {x x' : (gridSlice n m : SSet.{0}).obj (op ⦋0⦌)}, x = x' →
      pointedMap x 0 ≍ pointedMap x' 0 := by
    rintro x _ rfl
    rfl
  exact ((pointedMap_map g d.toSliceAlong 0).symm.trans (key (d.map_toSliceAlong g))).trans
    (heq_of_eq (h₀ (d.restrict g)))

/-- The lifts of aligned discs have these as their discs. -/
theorem isHullLift_hullLift (Y : PartialGrid n) : IsHullLift (hullLift m Y) where
  comp := pointed_hullObj
  ne_none p (s : Fin (activeCard Y p.1)) :=
    ne_of_eq_of_ne ((exists_discsGrid_hom p).choose_spec s) (Option.some_ne_none _)
  radius _ := le_rfl
  centre p s t h := by
    obtain rfl : s = t := Option.some.inj ((activeArrow_eq_some_iff.2 rfl).symm.trans h)
    exact hull_centre p.2.injective (isHullRadius_centre p.2) s

variable (m) (Y : PartialGrid n)

/-- The chains of aligned discs with families through their lifts. -/
noncomputable abbrev liftChains : SSet.{0} :=
  SSet.mappingSimplex (liftFamily (hullLift m Y))

/-- The lifts of aligned discs as arrows to `Y`. -/
noncomputable abbrev hullUnder : (LiftDiscs m Y)ᵒᵖ ⥤ Under (op Y) :=
  (hullLift m Y).op ⋙ liftUnder m Y

theorem cancels_hullUnder (r : (LiftDiscs m Y)ᵒᵖ) :
    Cancels (toLittleDiscs n).op (discsVertex n m) ((hullUnder m Y).obj r) :=
  cancels_of_forall_ne_none _ ((isHullLift_hullLift Y).ne_none r.unop)

/-- The families through lifts among those factoring through their maps. -/
noncomputable def liftToFactor : liftChains m Y ⟶ (SSet.mappingSimplex
    (factorFamily (toLittleDiscs n).op (discsVertex n m) (hullUnder m Y)) : SSet.{0}) :=
  SSet.Subcomplex.lift (SSet.mappingSimplex (liftFamily (hullLift m Y))).ι (by
    rintro L - ⟨z, rfl⟩ i
    obtain ⟨y, -, hy⟩ := z.2 i
    exact ⟨y, hy⟩)

/-- The cones of the families through lifts. -/
noncomputable def liftCone : liftChains m Y ⟶
    (SSet.baseChange.complex (nerveMap (Under.forget (op Y))) (gridSliceBase n m) : SSet.{0}) :=
  liftToFactor m Y ≫ underCone (cancels_hullUnder m Y)

/-- **The cones of families through lifts model the arrows over `Y`.** -/
theorem isWeakEquivalence_liftCone (hn : n ≠ 0) : IsWeakEquivalence (liftCone m Y) := by
  refine isWeakEquivalence_comp_underCone (cancels_hullUnder m Y) (liftToFactor m Y) ?_
  exact isWeakEquivalence_liftFamily_snd (isHullLift_hullLift Y) hn

/-- The pointed maps of the cones are those of the lifts. -/
theorem pointedChain_liftCone {L : SimplexCategoryᵒᵖ} (z : (liftChains m Y).obj L) :
    pointedChain ((liftCone m Y).app L z).1.1 =
      z.1.1 ⋙ (hullLift m Y).op ⋙ liftPointed m Y := by
  refine pointedMaps_ext (fun i ↦ ?_) fun _ ↦ HEq.rfl
  let z' := (liftToFactor m Y).app L z
  obtain ⟨y, hy, hyz⟩ := z.2 i
  have hf : factorAt z' i = y :=
    cancels_hullUnder m Y _ L ((compAt_factorAt z' i).trans hyz.symm)
  have h : pointedMap ((liftCone m Y).app L z).1.1 i ≍
      ((hullLift m Y).obj (z.1.1.obj i).unop).obj.hom :=
    (pointedMap_toSliceAlong (factorCone (cancels_hullUnder m Y) z') i).trans
      (heq_of_eq ((congrArg RectilinearFamily.map hf).trans hy))
  exact congrArg (fun q ↦ op (StructuredArrow.mk (T := occupied n)
    (Y := ((hullLift m Y).obj (z.1.1.obj i).unop).obj.right.left) q)) (eq_of_heq h)

end Canon.PartialGrid

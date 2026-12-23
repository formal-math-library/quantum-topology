import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertFibres
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertInitial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Inert pointed maps lift to arrows of little discs

The inert pointed maps into partial grids are the objects of a full subcategory, whose nerve is
the inert part of the nerve of all pointed maps. The arrows over it form a trivial fibration, so
it lifts to arrows of little discs by a right anodyne map onto the inert ones, and these are
final among all arrows.

## Main results

* `Canon.PartialGrid.exists_rightAnodyne_inertSlice`
* `Canon.PartialGrid.exists_inertSection`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.PartialGrid

variable (n : ℕ) (m : SegalGamma)

/-- The nerve of the inert pointed maps as the inert part of that of all pointed maps. -/
noncomputable def inertMapsIso : nerve (InertArrows n m)ᵒᵖ ≅ (inertMaps n m : SSet.{0}) where
  hom :=
    { app := fun k ↦ ↾fun c ↦ ⟨c ⋙ (ObjectProperty.ι _).op, fun i ↦ (c.obj i).unop.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun k ↦ ↾fun c ↦
        { obj := fun i ↦ op ⟨(c.1.obj i).unop, c.2 i⟩
          map := fun u ↦ (ObjectProperty.homMk (c.1.map u).unop).op
          map_id := fun i ↦ by exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
            (congrArg Quiver.Hom.unop (c.1.map_id i)))
          map_comp := fun u v ↦ by exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
            (congrArg Quiver.Hom.unop (c.1.map_comp u v))) }
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The inert pointed maps lift to the inert arrows of little discs by a right anodyne map. -/
theorem exists_rightAnodyne_inertSlice :
    ∃ s : nerve (InertArrows n m)ᵒᵖ ⟶ (inertSlice n m : SSet.{0}),
      s ≫ (inertSlice n m).ι ≫ toPointedMaps n m = nerveMap (ObjectProperty.ι _).op ∧
        SSet.rightAnodyne s := by
  obtain ⟨q, hq⟩ := SSet.exists_hom_of_rlp rlp_fromPreimage_toPointedMaps
    (𝟙 (inertMaps n m : SSet.{0}))
  refine ⟨(inertMapsIso n m).hom ≫ q, ?_, (SSet.rightAnodyne.cancel_left_of_respectsIso _ _).2
    (SSet.rightAnodyne_of_section rlp_fromPreimage_toPointedMaps hq)⟩
  calc ((inertMapsIso n m).hom ≫ q) ≫ (inertSlice n m).ι ≫ toPointedMaps n m
      = (inertMapsIso n m).hom ≫ (q ≫ (inertMaps n m).fromPreimage (toPointedMaps n m)) ≫
          (inertMaps n m).ι := by
        simp only [Category.assoc]
        rfl
    _ = nerveMap (ObjectProperty.ι _).op := by
        rw [hq, Category.id_comp]
        rfl

variable {n}

/-- **The inert pointed maps lift to arrows of little discs, finally among all arrows.** -/
theorem exists_inertSection (hn : n ≠ 0) :
    ∃ s : nerve (InertArrows n m)ᵒᵖ ⟶ (gridSlice n m : SSet.{0}),
      s ≫ toPointedMaps n m = nerveMap (ObjectProperty.ι _).op ∧ SSet.rightAnodyne s := by
  obtain ⟨s, hs, h⟩ := exists_rightAnodyne_inertSlice n m
  exact ⟨s ≫ (inertSlice n m).ι, (Category.assoc _ _ _).trans hs,
    SSet.rightAnodyne.comp_mem _ _ h (rightAnodyne_inertSlice m hn)⟩

end Canon.PartialGrid

import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismGeneral.Values.Proofs.Instances.Classes

/-!
# Units among the old data of a cancelling pair

The old data of a configuration of a cancelling pair carry a unit in every theory when their two
regular boxes are degenerate and their corner is, up to components, that of a birth member and of a
mirrored one.

## Main results

* `CobordismSingularities.classesOver_boundaryUnitClasses_eq_univ`
-/

open CategoryTheory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (cubeOld)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismSingularities

/-- Reading in two directions is natural. -/
theorem comp_cubeUnit {W W' : Local.Diagram 2} (f : W ⟶ W') : ∀ j : ℕ,
    f ≫ cubeUnit j W' = cubeUnit j W ≫ Functor.whiskerLeft (lastTwo j) ((cubeTwo j).map f)
  | 0 => (Category.comp_id f).trans (Category.id_comp _).symm
  | j + 1 => by
    have h := (extrudeAdjunction (.mk 1) (j + 2)).unit.naturality ((cubeTwo j).map f)
    change f ≫ cubeUnit j W' ≫ _ = (cubeUnit j W ≫ _) ≫ _
    rw [← Category.assoc, comp_cubeUnit f j, Category.assoc, Category.assoc]
    exact congrArg (cubeUnit j W ≫ ·) (congrArg (Functor.whiskerLeft (lastTwo j)) h)

variable {m : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 2)} {R Y : Local.Diagram (m + 2)}

/-- **Two members with one corner force a unit** on all old data with regular boxes and the same
corner. -/
theorem classesOver_boundaryUnitClasses_eq_univ (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (hR : IsConstantLast R) {g : R ⟶ Y}
    {o : (Local.part (cubeOld m)).toDiagram ⟶ Y}
    (ho : HasRegularBoxes (toLastTwo m
      (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) m ≫ o))
        (Functor.whiskerLeft (lastTwo m) g))
    {v : cubePart m Local.pairRegion ⟶ Y}
    (hv : IsBirthMember (toLastTwo m v) (Functor.whiskerLeft (lastTwo m) g))
    {v' : (Local.part mirrorRegion).toDiagram ⟶ lastTwo m ⋙ Y}
    (hv' : IsMirroredMember v' (Functor.whiskerLeft (lastTwo m) g))
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ toLastTwo m v)))
    (e' : SSet.π₀.mk (mapSpace.ofHom (cubePartMap m Local.pairCorner_le_old ≫
        cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) m ≫ o)) =
      SSet.π₀.mk (mapSpace.ofHom (cubePartMap m (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le)) ≫ v))) :
    Local.classesOver o (boundaryUnitClasses hC) = Set.univ := by
  refine (Local.classesOver_comp _ o _).symm.trans (classesOver_unitClasses_eq_univ_of_corner hC hR
    ho (Set.eq_univ_of_forall fun c => ?_))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective y
  let w := cubePartMap m (Local.pairOld_le.trans Local.pairCell_le) ≫ v
  have hw : toLastTwo m w = Local.Sub.homOfLE (Local.part_mono
      (Local.pairOld_le.trans Local.pairCell_le)) ≫ toLastTwo m v := by
    rw [toLastTwo, Functor.whiskerLeft_comp, ← Category.assoc, ← comp_cubeUnit, Category.assoc]
  have hr : HasRegularBoxes (toLastTwo m w) (Functor.whiskerLeft (lastTwo m) g) :=
    hw ▸ ⟨hv.left, hv.right⟩
  have hu : SSet.π₀.mk (mapSpace.ofHom f) ∈
      Local.classesOver w (unitClasses hC ∩ regularClasses C) :=
    ⟨mk_mem_classesOver_unitClasses_of_mirrored hC hA hR hv hv' e (mapSpace.ofHom f),
      (classesOver_regularClasses_eq_univ hC hR hr).ge (Set.mem_univ _)⟩
  have hi : ∀ A B : Set (SSet.π₀ (mapSpace (cubePart m Local.pairOld) (Local.model C))),
      Local.classesOver w (A ∩ B) = Local.classesOver w A ∩ Local.classesOver w B :=
    fun _ _ => rfl
  rw [unitClasses_inter_regularClasses hC, hi] at hu
  have hc := hu.1
  rw [← Local.classesOver_comp, Local.mk_mem_classesOver, mapSpace.precomp_ofHom] at hc
  have h : cubePartMap m Local.pairCorner_le_old ≫ w = cubePartMap m
      (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) ≫ v := by
    rw [← Category.assoc, ← Functor.map_comp, Local.Sub.homOfLE_comp]
  rw [h] at hc
  rw [Local.mk_mem_classesOver, mapSpace.precomp_ofHom]
  exact (congrArg (· ∈ capClasses hC) (mapSpace.π₀_mk_ofHom_comp_right e' f)).mpr hc

end CobordismSingularities

end

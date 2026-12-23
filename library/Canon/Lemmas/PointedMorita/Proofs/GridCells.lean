import Canon.Lemmas.PointedMorita.AlignedOpens
import Canon.Lemmas.PointedMorita.HyperplaneLabels
import Canon.Lemmas.PointedMorita.OccupiedGrid
import Canon.Lemmas.PointedMorita.Proofs.StratifiedFamilies

/-!
# The cells of grids over a stratification

The boxes of a grid over a stratification of `ℝⁿ` are an aligned family.  Its rows and labels are
those of the cells of the shape of the grid.

## Main definitions

* `FactorizationHomology.Stratification.gridsAligned X`: the boxes of grids, as aligned families of
  open boxes.
* `FactorizationHomology.Stratification.gridsAlignedIso X`: the cells of these boxes are the cells
  of the shapes of the grids.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X : Stratification n m}

/-- The start of an interval of a grid, on the line. -/
def lineLo (g : Grids.{u} X) (d : Fin n) (l : Fin (g.shape d).len) : ℝ :=
  (exists_mem_region_eq (g.2.1 d l).1 (g.2.1 d l).2.1).choose

/-- The end of an interval of a grid, on the line. -/
def lineHi (g : Grids.{u} X) (d : Fin n) (l : Fin (g.shape d).len) : ℝ :=
  (exists_mem_region_eq (g.2.1 d l).2.2.1 (g.2.1 d l).2.2.2.1).choose

variable (g : Grids.{u} X) (d : Fin n)

theorem shrink_lineLo (l : Fin (g.shape d).len) : shrink (lineLo g d l) = g.lo d l :=
  (exists_mem_region_eq (g.2.1 d l).1 (g.2.1 d l).2.1).choose_spec.2

theorem shrink_lineHi (l : Fin (g.shape d).len) : shrink (lineHi g d l) = g.hi d l :=
  (exists_mem_region_eq (g.2.1 d l).2.2.1 (g.2.1 d l).2.2.2.1).choose_spec.2

theorem startLabel_lineLo (l : Fin (g.shape d).len) :
    startLabel (X.cut d) (lineLo g d l) = (g.over.hom d).toOrderHom l.castSucc :=
  have h := (exists_mem_region_eq (g.2.1 d l).1 (g.2.1 d l).2.1).choose_spec.1
  startLabel_eq_of (X.strictMono_cut d).monotone (fun i hi => ((h i).1 hi).le) fun i => (h i).2

theorem stopLabel_lineHi (l : Fin (g.shape d).len) :
    stopLabel (X.cut d) (lineHi g d l) = (g.over.hom d).toOrderHom l.succ :=
  have h := (exists_mem_region_eq (g.2.1 d l).2.2.1 (g.2.1 d l).2.2.2.1).choose_spec.1
  stopLabel_eq_of (X.strictMono_cut d).monotone (fun i => (h i).1) fun i hi => ((h i).2 hi).le

theorem lineLo_lt_lineHi (l : Fin (g.shape d).len) : lineLo g d l < lineHi g d l :=
  strictMono_shrink.lt_iff_lt.1 (by
    rw [shrink_lineLo, shrink_lineHi]
    exact g.lo_lt_hi d l)

theorem lineHi_lt_lineLo {l l' : Fin (g.shape d).len} (h : l < l') :
    lineHi g d l < lineLo g d l' :=
  strictMono_shrink.lt_iff_lt.1 (by
    rw [shrink_lineLo, shrink_lineHi]
    exact g.hi_lt_lo d h)

theorem strictMono_lineLo : StrictMono (lineLo g d) := fun l _ h =>
  (lineLo_lt_lineHi g d l).trans (lineHi_lt_lineLo g d h)

/-- The box of a cell of a grid. -/
def gridBox (i : Fin (DeltaN.numCells g.shape)) : RnBox n :=
  .ofEnds (fun d => lineLo g d ((DeltaN.cellEquiv g.shape).symm i d))
    (fun d => lineHi g d ((DeltaN.cellEquiv g.shape).symm i d)) fun d => lineLo_lt_lineHi g d _

theorem openSet_gridBox (i : Fin (DeltaN.numCells g.shape)) :
    (gridBox g i).openSet = ((gridsFam X).obj g).mem i := by
  ext x
  refine RnBox.mem_set.trans (forall_congr' fun d => ?_)
  rw [gridBox, RnBox.lo_ofEnds, RnBox.hi_ofEnds, ← strictMono_shrink.lt_iff_lt,
    ← strictMono_shrink.lt_iff_lt (b := lineHi _ _ _), shrink_lineLo, shrink_lineHi]
  rfl

theorem lo_gridBox (i : Fin (DeltaN.numCells g.shape)) :
    (gridBox g i).lo d = lineLo g d ((DeltaN.cellEquiv g.shape).symm i d) :=
  congrFun (RnBox.lo_ofEnds _ _ _) d

theorem hi_gridBox (i : Fin (DeltaN.numCells g.shape)) :
    (gridBox g i).hi d = lineHi g d ((DeltaN.cellEquiv g.shape).symm i d) :=
  congrFun (RnBox.hi_ofEnds _ _ _) d

/-- The boxes of a grid are aligned. -/
theorem isAligned_gridBox : BoxTuple.IsAligned (.of (gridBox g)) := by
  refine ⟨fun i j h => (DeltaN.cellEquiv g.shape).symm.injective (funext fun d =>
    (strictMono_lineLo g d).injective ?_), fun i j d h h' => ?_⟩
  · rw [← lo_gridBox, ← lo_gridBox]
    exact congrArg (fun B : RnBox n => B.lo d) h
  · change (gridBox g i).lo d < (gridBox g j).hi d at h
    change (gridBox g j).lo d < (gridBox g i).hi d at h'
    change (gridBox g i).lo d = (gridBox g j).lo d ∧ (gridBox g i).hi d = (gridBox g j).hi d
    rw [lo_gridBox, hi_gridBox] at h h' ⊢
    rw [lo_gridBox, hi_gridBox]
    rcases lt_trichotomy ((DeltaN.cellEquiv g.shape).symm i d)
      ((DeltaN.cellEquiv g.shape).symm j d) with hd | hd | hd
    · exact ((lineHi_lt_lineLo g d hd).not_gt h').elim
    · rw [hd]
      exact ⟨rfl, rfl⟩
    · exact ((lineHi_lt_lineLo g d hd).not_gt h).elim

variable (X) in
/-- The functor that sends a grid to the aligned family of its boxes. -/
def gridsAligned :
    Grids.{u} X ⥤ (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory :=
  (BoxTuple.opensWith BoxTuple.IsAligned).lift (gridsFam X)
    fun g => ⟨gridBox g, openSet_gridBox g, isAligned_gridBox g⟩

/-- The boxes of the family of boxes of a grid are those of the grid. -/
theorem choose_gridsAligned (i : Fin (DeltaN.numCells g.shape)) :
    ((gridsAligned X).obj g).property.choose i = gridBox g i :=
  RnBox.set_injective (Set.preimage_injective.2 ULift.down_surjective (congrArg
    (fun U : TopologicalSpace.Opens (ULift.{u} (Fin n → ℝ)) => (U : Set (ULift.{u} (Fin n → ℝ))))
    ((((gridsAligned X).obj g).property.choose_spec.1 i).trans (openSet_gridBox g i).symm)))

theorem row_gridsAligned (a : Fin (DeltaN.numCells g.shape)) :
    ((cellsOfOpens X.cut).obj ((gridsAligned.{u} X).obj g)).row a d =
      lineLo g d ((DeltaN.cellEquiv g.shape).symm a d) :=
  (congrArg (fun B : RnBox n => B.lo d) (choose_gridsAligned g a)).trans (lo_gridBox g d a)

theorem row_gridsAligned_le_iff (a a' : Fin (DeltaN.numCells g.shape)) :
    ((cellsOfOpens X.cut).obj ((gridsAligned.{u} X).obj g)).row a d ≤
        ((cellsOfOpens X.cut).obj ((gridsAligned X).obj g)).row a' d ↔
      (DeltaN.cellEquiv g.shape).symm a d ≤ (DeltaN.cellEquiv g.shape).symm a' d := by
  rw [row_gridsAligned, row_gridsAligned, (strictMono_lineLo g d).le_iff_le]

theorem lo_gridsAligned (a : Fin (DeltaN.numCells g.shape)) :
    ((cellsOfOpens X.cut).obj ((gridsAligned.{u} X).obj g)).lo a d =
      (g.over.hom d).toOrderHom ((DeltaN.cellEquiv g.shape).symm a d).castSucc :=
  (congrArg (startLabel (X.cut d)) (row_gridsAligned g d a)).trans (startLabel_lineLo g d _)

theorem hi_gridsAligned (a : Fin (DeltaN.numCells g.shape)) :
    ((cellsOfOpens X.cut).obj ((gridsAligned.{u} X).obj g)).hi a d =
      (g.over.hom d).toOrderHom ((DeltaN.cellEquiv g.shape).symm a d).succ :=
  (congrArg (fun B : RnBox n => stopLabel (X.cut d) (B.hi d)) (choose_gridsAligned g a)).trans
    ((congrArg (stopLabel (X.cut d)) (hi_gridBox g d a)).trans (stopLabel_lineHi g d _))

variable (X) in
/-- The cells of the boxes of a grid are the cells of its shape. -/
def gridsAlignedIso : gridsAligned.{u} X ⋙ cellsOfOpens X.cut ≅
    Grid.toOver ⋙ OccupiedGrid.full X.shape ⋙ OccupiedGrid.toFamily X.shape :=
  NatIso.ofComponents (fun g => {
    hom := ⟨some, fun a b h d => by
        obtain rfl := Option.some_injective _ h
        exact ⟨(lo_gridsAligned g d a).ge, (hi_gridsAligned g d a).le⟩,
      fun a a' b b' h h' d hd => by
        obtain rfl := Option.some_injective _ h
        obtain rfl := Option.some_injective _ h'
        exact Nat.cast_le.2 ((row_gridsAligned_le_iff g d a a').1 hd)⟩
    inv := ⟨some, fun a b h d => by
        obtain rfl := Option.some_injective _ h
        exact ⟨(lo_gridsAligned g d a).le, (hi_gridsAligned g d a).ge⟩,
      fun a a' b b' h h' d hd => by
        obtain rfl := Option.some_injective _ h
        obtain rfl := Option.some_injective _ h'
        exact (row_gridsAligned_le_iff g d a a').2 (Nat.cast_le.1 hd)⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) fun {g g'} f => CellFamily.hom_ext (funext fun a => by
      change (Grid.cells.map f a).bind some = Grid.cells.map f a
      simp)

end FactorizationHomology.Stratification

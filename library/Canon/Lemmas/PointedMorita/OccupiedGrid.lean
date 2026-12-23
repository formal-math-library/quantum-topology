import Canon.Lemmas.Checks.PointedMorita.FlagGrids
import Canon.Lemmas.PointedMorita.Hat

/-!
# Grids with some of their cells occupied

An object of `Δⁿ_{/K}` is a full grid over `K`.  We let some of its cells be occupied and the others
empty.

## Main definitions

* `FactorizationHomology.OccupiedGrid K`: grids over `K` with occupied cells, and their category.
* `FactorizationHomology.OccupiedGrid.full`: the full grids, with `OccupiedGrid.toFull` from a grid
  to the full grid around it.
* `FactorizationHomology.OccupiedGrid.toFamily`: the functor that forgets the empty cells.
* `FactorizationHomology.CellFamily.hatGrid`: the grid around a family of cells, with these cells
  occupied.
* `FactorizationHomology.OccupiedGrid.fromHat`: the map to a grid from the grid around its occupied
  cells.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- A grid over the object `K` of `Δⁿ` with some of its cells *occupied*. -/
structure OccupiedGrid (K : Fin n → SimplexCategory) : Type u where
  /-- The grid. -/
  over : Over (DeltaN.of.{u} K)
  /-- The number of occupied cells. -/
  card : ℕ
  /-- The occupied cells. -/
  cell : Fin card ↪ DeltaN.Cell over.left.shape

namespace OccupiedGrid

variable {K : Fin n → SimplexCategory}

/-- A morphism of grids with occupied cells: a morphism of grids, in the opposite direction, such
that an occupied cell that is covered by a cell of the second grid is covered by an occupied one. -/
@[ext]
structure Hom (g g' : OccupiedGrid.{u} K) where
  /-- The morphism of grids. -/
  base : g'.over ⟶ g.over
  /-- The map of occupied cells. -/
  index : Fin g.card → Option (Fin g'.card)
  map_index : ∀ a, (index a).map g'.cell = DeltaN.cutCell base.left (g.cell a)

/-- A morphism of grids with occupied cells is determined by that of grids. -/
theorem Hom.ext_base {g g' : OccupiedGrid.{u} K} {f f' : Hom g g'} (h : f.base = f'.base) :
    f = f' := by
  obtain ⟨b, i, hi⟩ := f
  obtain ⟨b', i', hi'⟩ := f'
  obtain rfl : b = b' := h
  obtain rfl : i = i' := funext fun a =>
    Option.map_injective g'.cell.injective ((hi a).trans (hi' a).symm)
  rfl

/-- The category of grids with occupied cells. -/
instance category : Category.{0} (OccupiedGrid.{u} K) where
  Hom := Hom
  id g := ⟨𝟙 _, some, fun a => (DeltaN.cutCell_id _ _).symm⟩
  comp {g g' g''} f f' := ⟨f'.base ≫ f.base, fun a => (f.index a).bind f'.index, fun a => by
    rw [Over.comp_left, DeltaN.cutCell_comp, ← f.map_index a]
    rcases f.index a with _ | b
    · rfl
    · exact f'.map_index b⟩
  id_comp _ := Hom.ext_base (Category.comp_id _)
  comp_id _ := Hom.ext_base (Category.id_comp _)
  assoc _ _ _ := Hom.ext_base (Category.assoc _ _ _).symm

@[ext]
theorem hom_ext {g g' : OccupiedGrid.{u} K} {f f' : g ⟶ g'} (h : f.base = f'.base) : f = f' :=
  Hom.ext_base h

variable (K) in
/-- The functor to pointed finite sets: the occupied cells. -/
def index : OccupiedGrid.{u} K ⥤ FinPtd.{u} where
  obj g := FinPtd.of g.card
  map f := f.index

variable (K) in
/-- The full grids. -/
def full : (Over (DeltaN.of.{u} K))ᵒᵖ ⥤ OccupiedGrid.{u} K where
  obj X := ⟨X.unop, DeltaN.numCells X.unop.left.shape, (DeltaN.cellEquiv X.unop.left.shape).symm⟩
  map {X Y} f := ⟨f.unop, (DeltaN.cut n).map f.unop.left.op, fun a => by
    change ((DeltaN.cutCell _ _).map _).map _ = _
    simp⟩

/-- A grid with occupied cells maps to the full grid. -/
def toFull (g : OccupiedGrid.{u} K) : g ⟶ (full K).obj (op g.over) :=
  ⟨𝟙 _, fun a => some (DeltaN.cellEquiv _ (g.cell a)), fun a =>
    (congrArg some ((DeltaN.cellEquiv g.over.left.shape).symm_apply_apply _)).trans
      (DeltaN.cutCell_id g.over.left (g.cell a)).symm⟩

/-- A map to a full grid factors uniquely through the full grid around the source. -/
theorem toFull_comp (g : OccupiedGrid.{u} K) {X : (Over (DeltaN.of.{u} K))ᵒᵖ}
    (f : g ⟶ (full K).obj X) :
    g.toFull ≫ (full K).map (Quiver.Hom.op f.base) = f :=
  hom_ext (Category.comp_id _)

/-- The family of the occupied cells of a grid: the row of a cell is its number in the grid. -/
def family (g : OccupiedGrid.{u} K) : CellFamily.{u} K where
  card := g.card
  row a d := ((g.cell a d : ℕ) : ℝ)
  lo a d := (g.over.hom d).toOrderHom (g.cell a d).castSucc
  hi a d := (g.over.hom d).toOrderHom (g.cell a d).succ
  lo_le_hi a d := (g.over.hom d).toOrderHom.monotone Fin.castSucc_lt_succ.le
  lo_eq a b d h := by rw [Fin.ext (Nat.cast_injective h)]
  hi_eq a b d h := by rw [Fin.ext (Nat.cast_injective h)]
  hi_le_lo a b d h :=
    (g.over.hom d).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 (Nat.cast_lt.1 h))
  row_injective a b h :=
    g.cell.injective (funext fun d => Fin.ext (Nat.cast_injective (congrFun h d)))

/-- The step of a grid that covers the step of an occupied cell. -/
theorem cutIndex_of_index {g g' : OccupiedGrid.{u} K} (f : g ⟶ g') {a : Fin g.card}
    {b : Fin g'.card}
    (h : f.index a = some b) (d : Fin n) :
    (f.base.left d).toOrderHom (g'.cell b d).castSucc < (g.cell a d).succ ∧
      (g.cell a d).succ ≤ (f.base.left d).toOrderHom (g'.cell b d).succ :=
  (HigherCat.cutIndex_eq_succ_iff _ _ _).1 (FlagGrid.cutIndex_of_cutCell
    ((f.map_index a).symm.trans (congrArg (Option.map g'.cell) h)) d)

/-- The label of a vertex of the larger grid. -/
theorem hom_base {g g' : OccupiedGrid.{u} K} (f : g ⟶ g') (d : Fin n)
    (v : Fin ((g'.over.left.shape d).len + 1)) :
    (g.over.hom d).toOrderHom ((f.base.left d).toOrderHom v) = (g'.over.hom d).toOrderHom v :=
  congrArg (fun φ : g'.over.left ⟶ DeltaN.of K => (φ d).toOrderHom v) (Over.w f.base)

variable (K) in
/-- The functor that forgets the empty cells of a grid. -/
def toFamily : OccupiedGrid.{u} K ⥤ CellFamily.{u} K where
  obj g := g.family
  map {g g'} f := ⟨f.index, fun a b h d => by
      obtain ⟨h₁, h₂⟩ := cutIndex_of_index f h d
      have h₁' : (f.base.left d).toOrderHom (g'.cell b d).castSucc ≤ (g.cell a d).castSucc :=
        Fin.le_castSucc_iff.2 h₁
      exact ⟨(hom_base f d _).symm.le.trans ((g.over.hom d).toOrderHom.monotone h₁'),
        ((g.over.hom d).toOrderHom.monotone h₂).trans (hom_base f d _).le⟩,
      fun a a' b b' h h' d hd => by
      obtain ⟨h₁, -⟩ := cutIndex_of_index f h d
      obtain ⟨-, h₂⟩ := cutIndex_of_index f h' d
      have hd' : (g.cell a d).succ ≤ (g.cell a' d).succ := Fin.succ_le_succ_iff.2 (Nat.cast_le.1 hd)
      refine Nat.cast_le.2 (not_lt.1 fun hb => ?_)
      exact (h₁.trans_le (hd'.trans h₂)).not_ge
        ((f.base.left d).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 hb))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end OccupiedGrid

namespace CellFamily

variable {K : Fin n → SimplexCategory}

variable (K) in
/-- The grid around a family of cells, with the cells of the family occupied. -/
def hatGrid : WideSubcategory (totalMaps (index.{u} K)) ⥤ OccupiedGrid.{u} K where
  obj p := ⟨hatOver p.obj, p.obj.card, hatCell p.obj, hatCell_injective p.obj⟩
  map {p q} f := ⟨hatMap f.1 f.2, f.1.1, fun a => by
    rw [apply_eq_some f.1 f.2]
    exact (cutCell_hatMap f.1 f.2 a).symm⟩
  map_id p := OccupiedGrid.hom_ext (congrArg Quiver.Hom.unop ((hat K).map_id p))
  map_comp f g := OccupiedGrid.hom_ext (congrArg Quiver.Hom.unop ((hat K).map_comp f g))

end CellFamily

namespace OccupiedGrid

variable {K : Fin n → SimplexCategory}

/-- A vertex of a grid cuts the family of the occupied cells. -/
def vertexCut (g : OccupiedGrid.{u} K) (d : Fin n) (v : Fin ((g.over.left.shape d).len + 1)) :
    CellFamily.Cut g.family d where
  before := {a | (g.cell a d).succ ≤ v}
  label := (g.over.hom d).toOrderHom v
  mem_of_le _ _ h h' := (Fin.succ_le_succ_iff.2 (Nat.cast_le.1 h)).trans h'
  hi_le _ h := (g.over.hom d).toOrderHom.monotone h
  le_lo _ h := (g.over.hom d).toOrderHom.monotone (Fin.le_castSucc_iff.2 (not_le.1 h))

theorem vertexCut_mono (g : OccupiedGrid.{u} K) (d : Fin n) : Monotone (g.vertexCut d) :=
  fun _ _ h => ⟨fun _ ha => ha.trans h, (g.over.hom d).toOrderHom.monotone h⟩

/-- The grid around the occupied cells of a grid has a vertex for each vertex of the grid. -/
def fromHatBase (g : OccupiedGrid.{u} K) : g.over ⟶ CellFamily.hatOver g.family :=
  Over.homMk (fun d => SimplexCategory.Hom.mk
    ⟨fun v => (CellFamily.cutAt g.family d).symm (g.vertexCut d v),
      fun _ _ h => (CellFamily.cutAt g.family d).symm.monotone (g.vertexCut_mono d h)⟩) (by
    funext d
    ext v
    change Fin.val (CellFamily.cutAt g.family d ((CellFamily.cutAt g.family d).symm _)).label = _
    rw [OrderIso.apply_symm_apply]
    rfl)

variable (K) in
/-- The functor that forgets the empty cells, on the maps that forget no occupied cell. -/
def totalFamily : WideSubcategory (totalMaps (index.{u} K)) ⥤
    WideSubcategory (totalMaps (CellFamily.index.{u} K)) where
  obj g := ⟨g.obj.family⟩
  map f := ⟨(toFamily K).map f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem cutCell_fromHatBase (g : OccupiedGrid.{u} K) (a : Fin g.card) :
    DeltaN.cutCell g.fromHatBase.left (CellFamily.hatCell g.family a) = some (g.cell a) := by
  have h (d : Fin n) : HigherCat.cutIndex (g.fromHatBase.left d).toOrderHom
      (CellFamily.hatCell g.family a d).succ = (g.cell a d).succ := by
    refine (HigherCat.cutIndex_eq_succ_iff _ _ _).2 ⟨?_, ?_⟩
    · exact (((CellFamily.cutAt g.family d).symm.monotone (CellFamily.Cut.le_start_iff.2 fun h =>
        (Fin.castSucc_lt_succ (i := g.cell a d)).not_ge h)).trans
          (CellFamily.castSucc_hatStep g.family a d).ge).trans_lt Fin.castSucc_lt_succ
    · exact (CellFamily.succ_hatStep g.family a d).le.trans
        ((CellFamily.cutAt g.family d).symm.monotone (CellFamily.Cut.stop_le_iff.2
          (le_refl (g.cell a d).succ)))
  exact (dif_pos fun d => (h d).trans_ne (Fin.succ_ne_zero _)).trans
    (congrArg some (funext fun d => (Fin.pred_eq_iff_eq_succ _).2 (h d)))

/-- The cuts given by the vertices pull back. -/
theorem pull_vertexCut {g g' : OccupiedGrid.{u} K} (f : g ⟶ g') (hf : totalMaps (index K) f)
    (d : Fin n)
    (v : Fin ((g'.over.left.shape d).len + 1)) :
    (g'.vertexCut d v).pull ((toFamily K).map f) hf =
      g.vertexCut d ((f.base.left d).toOrderHom v) := by
  refine CellFamily.Cut.ext (Set.ext fun a => ?_) (hom_base f d v).symm
  obtain ⟨h₁, h₂⟩ := cutIndex_of_index f (CellFamily.apply_eq_some ((toFamily K).map f) hf a) d
  exact ⟨fun h => h₂.trans ((f.base.left d).toOrderHom.monotone h), fun h => not_lt.1 fun h' =>
    (h₁.trans_le h).not_ge ((f.base.left d).toOrderHom.monotone (Fin.le_castSucc_iff.2 h'))⟩

variable (K) in
/-- The map to a grid from the grid around its occupied cells. -/
def fromHat : totalFamily.{u} K ⋙ CellFamily.hatGrid K ⟶ wideSubcategoryInclusion _ where
  app g := ⟨g.obj.fromHatBase, some, fun a => (cutCell_fromHatBase g.obj a).symm⟩
  naturality {g g'} f := hom_ext (Over.OverMorphism.ext (funext fun d => by
    ext v
    refine congrArg Fin.val (congrArg (CellFamily.cutAt g.obj.family d).symm ?_)
    refine (congrArg (CellFamily.Cut.pull _ _)
      ((CellFamily.cutAt g'.obj.family d).apply_symm_apply _)).trans ?_
    exact pull_vertexCut f.1 f.2 d v))

end OccupiedGrid

end FactorizationHomology

import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.CartesianUnit
import Canon.Lemmas.InfinityCat.CoCartesianAlongRho
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveExtension
import Canon.Lemmas.PointedMorita.InertMaps

/-!
# Algebras on grids with occupied cells

Let `q` be a symmetric monoidal infinity-category whose unit is initial.  An algebra on the full
grids over `K` extends to the grids with occupied cells: the value of a grid is the source of a
Cartesian edge over the inclusion of its occupied cells in all cells.  We do this for the grids with
a property `P` that passes to cells.

## Main definitions

* `FactorizationHomology.OccupiedGrid.gridAdjunction`: the full grids are a reflective subcategory.
* `FactorizationHomology.OccupiedGrid.IsAlgebra`: algebras on grids with occupied cells.

## Main results

* `FactorizationHomology.OccupiedGrid.exists_isAlgebra`: algebras on full grids extend.
* `FactorizationHomology.OccupiedGrid.IsAlgebra.isCoCartesianEdge_of_isInert` and
  `FactorizationHomology.OccupiedGrid.IsAlgebra.isCartesianEdge_of_isInclusion`: an algebra sends
  inert maps to coCartesian edges and inclusions to Cartesian ones.
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat

noncomputable section

namespace InfinityCat

/-- A pointed map to one point that keeps one point only. -/
theorem NFin.mk₁_eq_rho {m k : ℕ} (hk : k = 1) (φ : FinPtd.of.{u} m ⟶ FinPtd.of k) (a : Fin m)
    (h : ∀ c b, φ c = some b ↔ c = a) : ComposableArrows.mk₁ φ = (NFin.rho m a).edge := by
  subst hk
  refine congrArg ComposableArrows.mk₁ (funext fun c => ?_)
  change _ = if c = a then some (0 : Fin 1) else none
  split_ifs with hc
  · exact (h c 0).2 hc
  · exact Option.eq_none_iff_forall_ne_some.2 fun b hb => hc ((h c b).1 hb)

end InfinityCat

namespace FactorizationHomology.OccupiedGrid

variable {n : ℕ} {K : Fin n → SimplexCategory} (P : ObjectProperty (Over (DeltaN.of.{u} K)))

/-- The grids with occupied cells whose grid has the property `P`. -/
abbrev On : ObjectProperty (OccupiedGrid.{u} K) :=
  fun g => P g.over

/-- The functor that forgets which cells are occupied. -/
def grid : (On P).FullSubcategory ⥤ P.FullSubcategoryᵒᵖ where
  obj g := op ⟨g.obj.over, g.property⟩
  map f := (ObjectProperty.homMk f.hom.base).op

/-- The full grids with the property `P`. -/
def fullOn : P.FullSubcategoryᵒᵖ ⥤ (On P).FullSubcategory :=
  (On P).lift (P.ι.op ⋙ full K) fun X => X.unop.property

/-- The full grids are a reflective subcategory. -/
def gridAdjunction : grid P ⊣ fullOn P where
  unit :=
    { app := fun g => ObjectProperty.homMk g.obj.toFull
      naturality := fun _ _ _ => ObjectProperty.hom_ext _ (hom_ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)) }
  counit := 𝟙 _
  left_triangle_components _ :=
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Category.id_comp _))
  right_triangle_components _ := ObjectProperty.hom_ext _ (hom_ext (Category.id_comp _))

instance : (fullOn P).Full :=
  ⟨fun f => ⟨(ObjectProperty.homMk f.hom.base).op, ObjectProperty.hom_ext _ (hom_ext rfl)⟩⟩

instance : (fullOn P).Faithful :=
  ⟨fun h => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg (fun f => f.hom.base) h))⟩

theorem fullOn_obj_injective : Function.Injective (fullOn P).obj :=
  fun _ _ h => unop_injective (ObjectProperty.FullSubcategory.ext
    (congrArg (fun g : (On P).FullSubcategory => g.obj.over) h))

/-- The objects with the property `P` can be restricted to a cell. -/
def HasCells : Prop :=
  ∀ X, P X → ∀ c, P (Over.mk (DeltaN.cellHom.{u} X.left.shape c ≫ X.hom))

variable {P} {V : SSet.{u}} {q : V ⟶ NFin.{u}} {M : nerve (On P).FullSubcategory ⟶ V}
  {g g' : (On P).FullSubcategory} {f : g ⟶ g'}

/-- The map from the full grid given by a map to a full grid. -/
def ofFull {X : P.FullSubcategoryᵒᵖ} (h : g ⟶ (fullOn P).obj X) : (grid P).obj g ⟶ X :=
  (ObjectProperty.homMk (X := X.unop) (Y := ⟨g.obj.over, g.property⟩) h.hom.base).op

theorem unit_comp_map_ofFull {X : P.FullSubcategoryᵒᵖ} (h : g ⟶ (fullOn P).obj X) :
    (gridAdjunction P).unit.app g ≫ (fullOn P).map (ofFull h) = h :=
  ObjectProperty.hom_ext _ (toFull_comp g.obj h.hom)

/-- The restriction of a grid to an occupied cell. -/
def toCell (hP : HasCells P) (g : (On P).FullSubcategory) (a : Fin g.obj.card) :
    g ⟶ (fullOn P).obj (op ⟨_, hP _ g.property (g.obj.cell a)⟩) :=
  (gridAdjunction P).unit.app g ≫ (fullOn P).map
    (ObjectProperty.homMk (Over.homMk (DeltaN.cellHom.{u} _ (g.obj.cell a)))).op

theorem comp_toCell_left (hP : HasCells P) (f : g ⟶ g') {a : Fin g.obj.card} {b : Fin g'.obj.card}
    (h : DeltaN.cellHom.{u} _ (g'.obj.cell b) ≫ f.hom.base.left =
      DeltaN.cellHom.{u} _ (g.obj.cell a)) :
    (f ≫ toCell hP g' b).hom.base.left = DeltaN.cellHom.{u} _ (g.obj.cell a) :=
  (congrArg (· ≫ f.hom.base.left) (Category.comp_id _)).trans h

/-- The occupied cells are among all cells. -/
theorem injective_map_toFull (g : OccupiedGrid.{u} K) :
    Function.Injective ((index K).map (toFull g)) := fun _ _ h =>
  g.cell.injective ((DeltaN.cellEquiv _).injective (Option.some_injective _ h))

/-- A map on the grids with occupied cells is an *algebra* if it sends the inclusions in the full
grids to Cartesian edges and the inert maps of full grids to coCartesian ones. -/
structure IsAlgebra (q : V ⟶ NFin.{u}) (M : nerve (On P).FullSubcategory ⟶ V) : Prop where
  comp_eq : M ≫ q = nerveMap ((On P).ι ⋙ index K)
  isCartesianEdge g :
    SSet.IsCartesianEdge q ((nerve.edgeMk ((gridAdjunction P).unit.app g)).map M).edge
  isCoCartesianEdge {X Y : P.FullSubcategoryᵒᵖ} (f : X ⟶ Y) : DeltaN.IsInert f.unop.hom.left →
    IsCoCartesianEdge q ((nerve.edgeMk ((fullOn P).map f)).map M).edge

namespace IsAlgebra

variable (hM : IsAlgebra q M)

include hM

theorem app_map (f : g ⟶ g') : q.app _ ((nerve.edgeMk f).map M).edge =
    (nerve.edgeMk ((index K).map f.hom)).edge :=
  (congrArg (fun φ => φ.app _ (nerve.edgeMk f).edge) hM.comp_eq).trans
    (InfinityCat.nerveMap_app_mk₁ ((On P).ι ⋙ index K) f)

variable (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)

include hq hu

/-- The restriction to a cell goes to a coCartesian edge. -/
theorem isCoCartesianEdge_cell {w : DeltaN.corolla n ⟶ DeltaN.of.{u} K} {hw : P (Over.mk w)}
    (h : g ⟶ (fullOn P).obj (op ⟨Over.mk w, hw⟩)) {a : Fin g.obj.card}
    (ha : h.hom.base.left = DeltaN.cellHom.{u} _ (g.obj.cell a)) :
    IsCoCartesianEdge q ((nerve.edgeMk h).map M).edge ∧
      q.app _ ((nerve.edgeMk h).map M).edge = (NFin.rho g.obj.card a).edge := by
  have hi : DeltaN.IsInert h.hom.base.left := by
    rw [ha]
    intro d i
    fin_cases i <;> rfl
  have hr : ∀ c b, h.hom.index c = some b ↔ c = a := fun c b =>
    index_eq_some_iff h.hom ((congrArg (· ≫ h.hom.base.left) (DeltaN.cellHom_corolla _)).trans
      ((Category.id_comp _).trans ha))
  refine ⟨?_, (hM.app_map h).trans (NFin.mk₁_eq_rho (DeltaN.numCells_corolla n) _ a hr)⟩
  refine hu.isCoCartesianEdge_comp hq (f := (index K).map (toFull g.obj)) (fun _ => nofun)
    (injective_map_toFull g.obj) (fun t ht => ?_)
    (((nerve.nonempty_compStruct_iff _ _ _).2 (unit_comp_map_ofFull h)).some.map M)
    (hM.app_map _) (hM.app_map _) (hM.isCartesianEdge g) (hM.isCoCartesianEdge _ hi)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ht
  replace hb : (DeltaN.cut n).map h.hom.base.left.op t = some b := hb
  rw [ha] at hb
  exact ⟨a, congrArg some ((DeltaN.cut_map_cellHom_eq_some_iff _ _ _ _).1 hb).symm⟩

variable (hP : HasCells P)

include hP

/-- **Inert maps of grids go to coCartesian edges.** -/
theorem isCoCartesianEdge_of_isInert (hf : IsInert f.hom) :
    IsCoCartesianEdge q ((nerve.edgeMk f).map M).edge := by
  refine hq.isCoCartesianEdge_of_rho _ (n := g'.obj.card) ?_ fun b => ?_
  · exact (congrArg (fun φ : nerve (On P).FullSubcategory ⟶ NFin =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm g')) hM.comp_eq).trans
        (HigherCat.nerveMap_app_nerveEquiv_symm ((On P).ι ⋙ index K) g')
  · obtain ⟨a, ha⟩ := hf b
    have hr := hM.isCoCartesianEdge_cell hq hu (toCell hP g' b) (a := b) (Category.comp_id _)
    exact ⟨_, _, _, hr.1, hr.2, ⟨((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.map M⟩,
      (hM.isCoCartesianEdge_cell hq hu (f ≫ toCell hP g' b) (comp_toCell_left hP f ha)).1⟩

/-- **Inclusions of grids go to Cartesian edges.** -/
theorem isCartesianEdge_of_isInclusion (hf : IsInclusion f.hom) :
    SSet.IsCartesianEdge q ((nerve.edgeMk f).map M).edge := by
  choose i hi using hf
  have h (a : Fin g.obj.card) : f.hom.index a = some (i a) :=
    (index_eq_some_iff f.hom (hi a)).2 rfl
  refine hu.isCartesianEdge_of_components hq (f := (index K).map f.hom) (fun a => ?_)
    (fun a a' h' => ?_) (hM.app_map f) fun a b hb => ?_
  · exact Option.ne_none_iff_exists'.2 ⟨_, h a⟩
  · exact (index_eq_some_iff f.hom (hi a')).1
      ((show f.hom.index a = f.hom.index a' from h').trans (h a'))
  · obtain rfl : i a = b := Option.some_injective _ ((h a).symm.trans hb)
    have hr := hM.isCoCartesianEdge_cell hq hu (toCell hP g' (i a)) (a := i a) (Category.comp_id _)
    exact ⟨_, _, _, ⟨((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.map M⟩, hr.2, hr.1,
      (hM.isCoCartesianEdge_cell hq hu (f ≫ toCell hP g' (i a)) (comp_toCell_left hP f (hi a))).1⟩

end IsAlgebra

variable (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)

include hq hu

/-- Every object over a full grid has a Cartesian edge over the inclusion of some of its cells. -/
theorem exists_isCartesianEdge_unit (g : (On P).FullSubcategory) (y : V _⦋0⦌)
    (hy : q.app _ y = (nerveMap ((On P).ι ⋙ index K)).app (op ⦋0⦌)
      (nerveEquiv.symm ((fullOn P).obj ((grid P).obj g)))) :
    ∃ e : V _⦋1⦌, V.δ 0 e = y ∧ q.app _ e = (nerveMap ((On P).ι ⋙ index K)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((gridAdjunction P).unit.app g)) ∧ SSet.IsCartesianEdge q e := by
  obtain ⟨e, he, hq, hc⟩ := hu.exists_isCartesianEdge hq (f := (index K).map (toFull g.obj))
    (fun _ => nofun) (injective_map_toFull g.obj)
    (hy.trans (HigherCat.nerveMap_app_nerveEquiv_symm _ _))
  exact ⟨e, he, hq.trans (InfinityCat.nerveMap_app_mk₁ ((On P).ι ⋙ index K)
    ((gridAdjunction P).unit.app g)).symm, hc⟩

/-- **Algebras on full grids extend to grids with occupied cells.** -/
theorem exists_isAlgebra {M : nerve P.FullSubcategoryᵒᵖ ⟶ V}
    (hM : M ≫ q = nerveMap ((P.ι ⋙ Over.forget _).op ⋙ DeltaN.cut n))
    (hMi : ∀ {X Y : P.FullSubcategoryᵒᵖ} (f : X ⟶ Y), DeltaN.IsInert f.unop.hom.left →
      IsCoCartesianEdge q ((nerve.edgeMk f).map M).edge) :
    ∃ M', IsAlgebra q M' ∧ nerveMap (fullOn P) ≫ M' = M := by
  have hi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨M', hM', hM'q, hM'c⟩ := exists_extension_of_reflective (gridAdjunction P)
    (fullOn_obj_injective P) (q := q) (v := nerveMap ((On P).ι ⋙ index K))
    (exists_isCartesianEdge_unit hq hu) M hM
  refine ⟨M', ⟨hM'q, hM'c, fun f hf => ?_⟩, hM'⟩
  subst hM'
  exact cast (congrArg (fun e => IsCoCartesianEdge q (M'.app _ e))
    (InfinityCat.nerveMap_app_mk₁ (fullOn P) f)) (hMi f hf)

end FactorizationHomology.OccupiedGrid

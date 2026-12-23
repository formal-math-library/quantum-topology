import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialCells
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialTransformations

/-!
# Maps and pullbacks of cells

Cells on the objects of a simplicial category can be pulled back along functors, and maps of cells
give functors between the objects with cells.

## Main definitions

* `HigherFusion.SimplicialCells.Map C D`: maps of cells.
* `HigherFusion.SimplicialCells.comap`: the pullback of cells along a functor.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.SimplicialCells

variable {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {m n : SimplexCategoryᵒᵖ}

theorem push_heq (C : SimplicialCells W) {X X' Y Y' : (W.obj n).carrier} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : f ≍ f') {c : C.cells X} {c' : C.cells X'} (hc : c ≍ c') :
    C.push f c ≍ C.push f' c' := by
  subst hX hY
  rw [eq_of_heq hf, eq_of_heq hc]

theorem pull_heq (C : SimplicialCells W) (φ : m ⟶ n) {X X' : (W.obj m).carrier} (hX : X = X')
    {c : C.cells X} {c' : C.cells X'} (hc : c ≍ c') : C.pull φ c ≍ C.pull φ c' := by
  subst hX
  rw [eq_of_heq hc]

theorem obj_naturality (Φ : V ⟶ W) (φ : m ⟶ n) (X : (V.obj m).carrier) :
    (W.map φ).1.obj ((Φ.app m).1.obj X) = (Φ.app n).1.obj ((V.map φ).1.obj X) :=
  Functor.congr_obj (SimplicialTransformation.naturality_functor Φ φ).symm X

/-- The pullback of cells along a functor. -/
def comap (C : SimplicialCells W) (Φ : V ⟶ W) : SimplicialCells V where
  cells {n} X := C.cells ((Φ.app n).1.obj X)
  push {n} {X Y} f := C.push ((Φ.app n).1.map f)
  push_id c := (congrArg (C.push · c) ((Φ.app _).1.map_id _)).trans (C.push_id c)
  push_comp f g c := (congrArg (C.push · c) ((Φ.app _).1.map_comp f g)).trans (C.push_comp _ _ c)
  push_involution c := (congrArg (C.push · c) ((Φ.app _).2 _)).trans (C.push_involution c)
  pull φ X c := cast (congrArg C.cells (obj_naturality Φ φ X)) (C.pull φ c)
  pull_push {m n} φ X Y f c := by
    refine eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (C.pull_push φ _ c)).trans ?_))
    exact C.push_heq (obj_naturality Φ φ X) (obj_naturality Φ φ Y) (Functor.hcongr_hom
      (SimplicialTransformation.naturality_functor Φ φ).symm f) (cast_heq _ _).symm
  pull_id c := (cast_heq _ _).trans (C.pull_id c)
  pull_comp {l m n} φ ψ X c := (cast_heq _ _).trans ((C.pull_comp φ ψ c).trans
    ((C.pull_heq ψ (obj_naturality Φ φ X) (cast_heq _ _).symm).trans (cast_heq _ _).symm))

/-- The objects with pulled back cells map to the objects with cells. -/
def comapTotal (C : SimplicialCells W) (Φ : V ⟶ W) : (C.comap Φ).total ⟶ C.total where
  app n := ⟨{ obj := fun X => ⟨(Φ.app n).1.obj X.base, X.cells⟩
              map := fun f => ⟨(Φ.app n).1.map f.1, f.2⟩
              map_id := fun X => Subtype.ext ((Φ.app n).1.map_id X.base)
              map_comp := fun f g => Subtype.ext ((Φ.app n).1.map_comp f.1 g.1) },
    fun X => Subtype.ext ((Φ.app n).2 X.base)⟩
  naturality m n φ := by
    have h (X : (C.comap Φ).Total m) : (⟨(Φ.app n).1.obj ((V.map φ).1.obj X.base),
        (C.comap Φ).pull φ X.cells⟩ : C.Total n) =
          ⟨(W.map φ).1.obj ((Φ.app m).1.obj X.base), C.pull φ X.cells⟩ :=
      Total.ext_heq (obj_naturality Φ φ X.base).symm (cast_heq _ _)
    refine Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) ?_)
    exact Functor.hcongr_hom (SimplicialTransformation.naturality_functor Φ φ) f.1

/-- A map of cells. -/
structure Map (C D : SimplicialCells W) where
  /-- The images of cells. -/
  app {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} : C.cells X → D.cells X
  /-- They are natural in the object. -/
  push {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (f : X ⟶ Y) (c : C.cells X) :
    app (C.push f c) = D.push f (app c)
  /-- They commute with restriction. -/
  pull {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (W.obj m).carrier} (c : C.cells X) :
    app (C.pull φ c) = D.pull φ (app c)

/-- A map of cells on the objects with cells. -/
def Map.total {C D : SimplicialCells W} (α : C.Map D) : C.total ⟶ D.total where
  app n := ⟨{ obj := fun X => ⟨X.base, α.app X.cells⟩
              map := fun f => ⟨f.1, by rw [← α.push, f.2]⟩ }, fun _ => rfl⟩
  naturality m n φ := by
    have h (X : C.Total m) : (⟨(W.map φ).1.obj X.base, α.app (C.pull φ X.cells)⟩ : D.Total n) =
        ⟨(W.map φ).1.obj X.base, D.pull φ (α.app X.cells)⟩ := congrArg _ (α.pull φ X.cells)
    exact Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) HEq.rfl)

end HigherFusion.SimplicialCells

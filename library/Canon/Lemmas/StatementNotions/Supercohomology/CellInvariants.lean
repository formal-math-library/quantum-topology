import Canon.Lemmas.StatementNotions.Supercohomology.Thickening
import Canon.Lemmas.StatementNotions.Supercohomology.UnsignedCells

/-!
# Invariants of cells

A value of cells that does not change along morphisms gives a map from the space of the objects with
cells.

## Main definitions

* `HigherFusion.SimplicialCells.Invariant C S`: the invariants of cells with values in `S`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.SimplicialCells

variable {V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {C : SimplicialCells V} {S T : SSet.{u}}

/-- Values of cells in a simplicial set that do not change along morphisms. -/
structure Invariant (C : SimplicialCells V) (S : SSet.{u}) where
  /-- The value. -/
  app {n : SimplexCategoryᵒᵖ} {X : (V.obj n).carrier} : C.cells X → S.obj n
  /-- Morphisms do not change the value. -/
  push {n : SimplexCategoryᵒᵖ} {X Y : (V.obj n).carrier} (f : X ⟶ Y) (c : C.cells X) :
    app (C.push f c) = app c
  /-- The value restricts to the faces. -/
  pull {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (V.obj m).carrier} (c : C.cells X) :
    app (C.pull φ c) = S.map φ (app c)

namespace Invariant

theorem app_obj (v : C.Invariant S) {n : SimplexCategoryᵒᵖ} {r : ℕ}
    (x : ComposableArrows (C.Total n) r) (j : Fin (r + 1)) :
    v.app (x.obj j).cells = v.app x.left.cells := by
  rw [← (x.map (homOfLE (Fin.zero_le j))).2]
  exact v.push _ _

/-- The map of spaces of an invariant. -/
noncomputable def map (v : C.Invariant S) :
    (Superspace.diagonal.obj (C.total ⋙ InvolutiveCat.superspace)).X ⟶ S where
  app n := ↾fun x => v.app (ComposableArrows.left (C := C.Total n) x).cells
  naturality m n φ := by
    ext x
    exact (v.pull φ _).trans (congrArg (S.map φ) (v.app_obj x (φ.unop.toOrderHom 0)))

end Invariant

end HigherFusion.SimplicialCells

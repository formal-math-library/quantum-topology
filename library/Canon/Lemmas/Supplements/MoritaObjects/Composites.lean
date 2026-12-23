import Canon.Lemmas.Supplements.MoritaObjects.LastDirection

/-!
# The composite side of a triangle

## Main definitions

* `Supplements.compositeSide`: from the triangles of a simplicial space to their long side, the
  composite of the other two.
* `Supplements.lastComposite`: the same in the last direction of a 3-uple simplicial space, for
  cells with one interval in the first two directions.
-/

open CategoryTheory Simplicial Opposite

namespace Supplements

/-- The side of a triangle that is the composite of the others. -/
def compositeSide : op (fun _ : Fin 1 => ⦋2⦌) ⟶ op (fun _ : Fin 1 => ⦋1⦌) :=
  Quiver.Hom.op fun _ => SimplexCategory.δ 1

/-- The side that is the composite of the others in the last direction, of the cells with one
interval in the first two directions. -/
def lastComposite :
    op (appendEntry.obj (⦋2⦌, ![⦋1⦌, ⦋1⦌])) ⟶ op (appendEntry.obj (⦋1⦌, ![⦋1⦌, ⦋1⦌])) :=
  (appendEntry.map (Prod.mkHom (SimplexCategory.δ 1) (𝟙 _))).op

end Supplements

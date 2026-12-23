import Canon.HigherCat.DeloopingObjects
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjoints

/-!
# The index of `k`-morphisms

The proofs define the index `([1], …, [1], [0], …, [0])` of the `k`-morphisms of an n-fold Segal
space by recursion on its entries, the official `HigherCat.cellIndex` lists the entries. The two are
equal, for all `k` and `n`, also for `k` greater than `n`.

## Main results

* `Published3.Links.CellIndex.cell_eq_cellIndex`: the two indices are equal.
* `Published3.Links.CellIndex.obj_cell_eq_deloopingObjects`: the level there is the space of objects
  of the category with `k`-fold delooping the given space.
-/

universe u

open CategoryTheory Opposite

namespace Published3.Links.CellIndex

/-- **The index of `k`-morphisms of the proofs is the official one.** -/
theorem cell_eq_cellIndex (k n : ℕ) : Canon.MultiSimplex.cell k n = HigherCat.cellIndex n k :=
  funext fun i => SimplexCategory.ext (by
    rw [Canon.MultiSimplex.cell_len, HigherCat.cellIndex]
    split_ifs <;> rfl)

/-- The level of an n-uple simplicial space at the index of `k`-morphisms is the space of objects of
the category that it deloops `k` times. -/
theorem obj_cell_eq_deloopingObjects (k : ℕ) {n : ℕ} (X : Canon.MultiSimplicialSpace.{u} n) :
    X.obj (op (Canon.MultiSimplex.cell k n)) = HigherCat.deloopingObjects k X := by
  rw [cell_eq_cellIndex, HigherCat.deloopingObjects]

end Published3.Links.CellIndex

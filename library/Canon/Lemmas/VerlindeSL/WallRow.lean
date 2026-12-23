/-
The tableau of a path of alcove diagrams to a row, followed by the next cell of the row.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRow
import Canon.Lemmas.VerlindeSL.WallElement

/-!
# The wall tableau of a path to a row

The tableau `KazhdanWenzl.Alc.wallStd` of a path of alcove diagrams to a row, followed by the
cell after the first row, is the row tableau with one more cell: the entry `j + 1` lies in the
column of index `j`, and the contents are `0, 1, 2, …`. For the row with `l - n` cells this is
the tableau of the wall remainder, the symmetric power of the vector object that vanishes in the
Verlinde category.

* `KazhdanWenzl.Alc.box_wallStd_of_forall_fst`:
  its cells and its contents.
-/

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable {n l : ℕ}

/-- The tableau of a path to a label whose cells lie in the first row, followed by the cell
after the first row, has the entry `j + 1` in the column of index `j`. -/
theorem box_wallStd_of_forall_fst {m : ℕ} {μ : Alc n l m} (hμ : ∀ x ∈ μ.1.1, x.1 = 0)
    (s : PieriPath (edge n l) m μ) (j : Fin (m + 1)) : (wallStd n l s).box j = (0, j.val) := by
  refine (wallStd n l s).box_eq_of_forall_fst (fun i => ?_) j
  induction i using Fin.lastCases with
  | last => rw [box_wallStd_last]
  | cast i =>
    have h1 : (wallStd n l s).box i.castSucc = (pathStd n l s).box i := by
      rw [← Std.trunc_box, trunc_wallStd]
    rw [h1, pathStd_box_of_forall_fst hμ s i]

end Alc

end KazhdanWenzl

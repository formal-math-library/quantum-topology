/-
The wall tableaux of the alcove diagrams with equal lower rows, from those with one row.
-/
import Canon.Lemmas.VerlindeSL.WordShift
import Canon.Lemmas.VerlindeSL.WallElement
import Canon.Lemmas.KazhdanWenzl.AlcoveAddColumn

/-!
# The wall tableaux under the addition of columns

Let `q` be a complex unit with `q ^ 2` of order `l > n`. For a path `s` of alcove diagrams to a
diagram `μ` on the wall, the wall tableau `KazhdanWenzl.Alc.wallStd n l s` is the tableau of
the path followed by the cell after the first row, which leaves the alcove. Adding a column of
`n` cells in front of the path moves the wall tableau one column to the right
(`HeckeAlgebraB.ContentRep.IsColumnShift`), and this preserves negligible idempotents
(`VerlindeSL.isNegligible_pathIdem_of_isColumnShift`). A diagram on the wall whose rows after
the first are equal is a diagram with one row with columns added, so the negligibility of the
wall remainder of some path to it follows from the case of one row
(`VerlindeSL.exists_isNegligible_wallIdem_of_rows_eq_of_row`).
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl YoungDiagram
  HeckeAlgebraB.ContentRep

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- Adding a column in front of a path of alcove diagrams moves its wall tableau one column to
the right. -/
theorem isColumnShift_wallStd (hn : 0 < n) (hnl : n < l) {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (Alc.edge n l) m μ) :
    IsColumnShift n (Std.column n) (m + 1) (Alc.wallStd n l s)
      (Alc.wallStd n l (Alc.addColPath hnl s)) := by
  refine IsColumnShift.succ _ _ ?_ ?_ ?_
  · rw [Alc.trunc_wallStd, Alc.trunc_wallStd]
    exact Alc.isColumnShift_pathStd hnl s
  · refine (Alc.content_wallStd_last n l (Alc.addColPath hnl s)).trans ?_
    rw [Alc.content_wallStd_last, Alc.rowLen_addCol, if_pos hn]
    push_cast
    rfl
  · rw [Alc.trunc_wallStd, Alc.trunc_wallStd, Alc.shape_pathStd, Alc.shape_pathStd]
    exact Alc.addContents_addCol μ

/-- **The wall remainders over the diagrams with equal lower rows.** Let `q ^ 2` have order
`l > n`. If over every alcove diagram with one row some path has a negligible wall remainder on
words, then so has some path over every alcove diagram whose rows after the first are equal. -/
theorem exists_isNegligible_wallIdem_of_rows_eq_of_row (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l)
    (hrow : ∀ (m : ℕ) (μ : Alc n l m), μ.1.1.rowLen 1 = 0 →
      ∃ s : PieriPath (Alc.edge n l) m μ, IsNegligible (wallIdem q n l m μ s)) :
    ∀ (m : ℕ) (μ : Alc n l m), μ.1.1.rowLen 1 = μ.1.1.rowLen (n - 1) →
      ∃ s : PieriPath (Alc.edge n l) m μ, IsNegligible (wallIdem q n l m μ s) := by
  intro m μ hμ
  obtain ⟨a, ha⟩ : ∃ a, μ.1.1.rowLen (n - 1) = a := ⟨_, rfl⟩
  induction a generalizing m μ with
  | zero => exact hrow m μ (hμ.trans ha)
  | succ a ih =>
    obtain ⟨m', κ, rfl, hκ⟩ := Alc.exists_addCol_eq (by omega) μ (by omega)
    obtain rfl : Alc.addCol κ = μ := Alc.ext hκ
    have hrl : ∀ i, i < n → κ.1.1.rowLen i + 1 = (Alc.addCol κ).1.1.rowLen i := by
      intro i hi
      rw [Alc.rowLen_addCol, if_pos hi]
    have e0 := hrl 0 (by omega)
    have e1 := hrl 1 (by omega)
    have e2 := hrl (n - 1) (by omega)
    obtain ⟨s', hs'⟩ := ih m' κ (by omega) (by omega)
    refine ⟨Alc.addColPath hnl s', ?_⟩
    by_cases hw : (Alc.addCol κ).1.1.rowLen 0 < (Alc.addCol κ).1.1.rowLen (n - 1) + (l - n)
    · rw [wallIdem_eq_zero hn hl hnl _ _ _ hw]
      exact isNegligible_zero _
    · rw [wallIdem_eq_pathIdem hn hl hnl _ _ _ hw]
      rw [wallIdem_eq_pathIdem hn hl hnl _ _ _ (by omega)] at hs'
      exact isNegligible_pathIdem_of_isColumnShift (by omega) (hl ▸ hnl)
        (isColumnShift_wallStd (by omega) hnl s') hs'

end VerlindeSL

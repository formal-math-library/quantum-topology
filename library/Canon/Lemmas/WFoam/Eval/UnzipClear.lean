import Canon.Lemmas.WFoam.Eval.UnzipStem
import Canon.Lemmas.WFoam.Eval.UnzipValue
import Canon.Lemmas.WFoam.Eval.MoveR4
import Canon.Lemmas.WFoam.Eval.Reidemeister

/-!
# The value of the unzip of an edge without wens

R4 and OC keep the value, and so do equalities of diagrams on a skeleton and renumberings. So
the unzip of an edge without wens commutes with the value: clear the edge of its crossings and
unzip the bare edge.

## Main results

* `WFoamB.ArrowSpace.value_edgeUnzipFrom_of_wenFree`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

omit [CharZero K] in
/-- A recoding keeps the value. -/
theorem value_eq_of_recode (X : BoxValues K) {d d' : Diagram Bool} (h : Recode d d') :
    value K o X d' = value K o X d := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨ha, hb, h | h⟩ := hs
    · exact (value_same K o X ha hb h).symm.trans ih
    · exact (value_renumber K o X ha h).trans ih

/-- The moves that clear a stem keep the value. -/
theorem value_eq_of_stemMoves {W : ℕ → Series K 2} (hW : ∀ u, IsVertexSeries (W u))
    (C : Series K 1) {d d' : Diagram Bool} (h : Relation.ReflTransGen StemMove d d') :
    value K o (BoxValues.standard W C) d' = value K o (BoxValues.standard W C) d := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨ha, -, h | h⟩ := hs
    · exact (value_eq_of_moveR4 o hW C ha h).trans ih
    · exact (value_moveOC K o _ (fun _ => rfl) ha h).trans ih

/-- **The unzip of an edge without wens commutes with the value.** -/
theorem value_edgeUnzipFrom_of_wenFree {W W' : ℕ → Series K 2} (C : Series K 1)
    (hW : ∀ u, IsVertexSeries (W u)) {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (hu : EdgeUnzippable v v' d) (heq : W v' = W v)
    (hW' : ∀ u, u ≠ v → u ≠ v' → W' (shiftDown [v, v'] u) = W u) :
    value K o (BoxValues.standard W' C) (edgeUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  obtain ⟨d', hm, -, hd', hu', hs', hr⟩ := exists_bare_edgeUnzip hd hu hs hw
  rw [← value_eq_of_recode K o _ hr, value_edgeUnzipFrom K o C hd' hs' hu' (hW v) heq hW',
    value_eq_of_stemMoves K o hW C hm]

end ArrowSpace

end WFoamB

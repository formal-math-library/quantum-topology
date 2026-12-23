import Canon.Lemmas.WFoam.SKTG.Plane.Cut

/-!
# Insertions of planar diagrams

The insertion of a planar diagram with two ends into an edge or a closed component of a planar
diagram is planar.

## Main results

* `WFoamB.SKTG.insert_eq_plug`, `WFoamB.SKTG.insertLoop_eq_plug`.
* `WFoamB.SKTG.IsDiagram.insert`, `WFoamB.SKTG.IsDiagram.insertLoop`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {T S : Diagram Bool}

theorem insert_eq_plug {ε : End} {t : Strand} (ht : T.strandAt ε = some t) (h : Insertable S) :
    insert ε T S = plug (if S.isOut (End.tangle 0) then 1 else 0)
      (cutEdge t 0 (if S.isOut (End.tangle 0) then 1 else 0) T) S := by
  unfold SKTG.insert
  rw [ht]
  dsimp only
  rw [if_pos h, show (juxt T S).strands.erase t = _ from
    List.erase_append_left _ (List.mem_of_find?_eq_some ht)]
  rfl

theorem insertLoop_eq_plug {k : ℕ} (hk : k < T.loops.length) (h : Insertable S) :
    insertLoop k T S = plug (if S.isOut (End.tangle 0) then 1 else 0)
      (cutLoop k 0 (if S.isOut (End.tangle 0) then 1 else 0) T) S := by
  unfold SKTG.insertLoop
  rw [List.getElem?_eq_getElem hk]
  dsimp only
  rw [if_pos h, show (juxt T S).loops.eraseIdx k = _ from List.eraseIdx_append_of_lt_length hk _]
  unfold plug cutLoop
  rw [List.getD_eq_getElem _ _ hk, List.rotate_zero]
  rfl

theorem insert_of_not_insertable (h : ¬ Insertable S) (ε : End) (T : Diagram Bool) :
    insert ε T S = T := by
  unfold SKTG.insert
  split
  · rfl
  · exact if_neg h

theorem insertLoop_of_not_insertable (h : ¬ Insertable S) (k : ℕ) (T : Diagram Bool) :
    insertLoop k T S = T := by
  unfold SKTG.insertLoop
  split
  · rfl
  · exact if_neg h

/-- **The insertion of a planar diagram into an edge of a planar diagram is planar.** -/
theorem IsDiagram.insert (hT : IsDiagram T) (hS : IsDiagram S) (ε : End) :
    IsDiagram (insert ε T S) := by
  by_cases h : Insertable S
  · cases ht : T.strandAt ε with
    | none =>
      unfold SKTG.insert
      rwa [ht]
    | some t =>
      rw [insert_eq_plug ht h]
      exact hT.plug_cutEdge hS h (List.mem_of_find?_eq_some ht) 0
  · rwa [insert_of_not_insertable h]

/-- **The insertion of a planar diagram into a closed component of a planar diagram is planar.** -/
theorem IsDiagram.insertLoop (hT : IsDiagram T) (hS : IsDiagram S) (k : ℕ) :
    IsDiagram (insertLoop k T S) := by
  by_cases h : Insertable S
  · by_cases hk : k < T.loops.length
    · rw [insertLoop_eq_plug hk h]
      exact hT.plug_cutLoop hS h hk 0
    · unfold SKTG.insertLoop
      rwa [List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rwa [insertLoop_of_not_insertable h]

end WFoamB.SKTG

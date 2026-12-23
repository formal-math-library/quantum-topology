import Canon.Lemmas.WFoam.ChordRel.Anywhere

/-!
# The place on the edge in the operations on chord diagrams

* `WFoamB.ChordRel.chordBinary_place`: modulo 4T and VI it does not matter after how many chord
  ends of an edge a chord diagram is inserted into it or stuck onto it.
-/

namespace WFoamB.ChordRel

open SKTG ChordSpace

/-- **The place on the edge does not matter.**  The insertion of a chord diagram into an edge and
the stick-on to an edge may be done after any number `m` of the chord ends of the edge: modulo the
relations 4T and VI the results are the values of the operations on chord diagrams. -/
theorem chordBinary_place {K : Type*} [Field K] {T S : Diagram Unit} (hT : IsChordDiagram T)
    (hS : IsChordDiagram S) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) :
    (Insertable S → chordSum K [(1, insertAfter s m T S)] -
        chordSum K (chordBinary (.inl (.inl ε)) T S) ∈ ChordRel K) ∧
      (S.ends = 1 → ∀ sg, chordSum K [(1, stickAfter s m sg T S)] -
        chordSum K (chordBinary (.inr (.inr (.inl ε, sg))) T S) ∈ ChordRel K) := by
  refine ⟨fun h => ?_, fun h sg => ?_⟩
  · rw [chordBinary, if_pos ⟨Option.isSome_of_eq_some hs, h⟩]
    exact insertAfter_sub_mem hT hS h hs m
  · rw [chordBinary, if_pos ⟨Option.isSome_of_eq_some hs, h⟩]
    exact stickAfter_sub_mem hT hS h hs m sg

end WFoamB.ChordRel

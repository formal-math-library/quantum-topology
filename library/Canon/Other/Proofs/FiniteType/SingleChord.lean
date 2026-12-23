import Canon.Other.Proofs.FiniteType.ChordOperations

/-!
# One-chord diagrams on strands

The diagram with a single chord joining two given strands, as an element of the completed algebra
of chord diagrams.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

namespace ChordWord

/-- The chord word of a single chord from strand `i` to strand `j`. -/
def singleChord (i j : Fin m) : ChordWord (Skeleton.strands m) (Fin 1) where
  word := Sum.elim (fun c => c.elim0) fun s =>
    (if s = i then [0] else []) ++ if s = j then [0] else []
  count_eq_two a := by
    obtain rfl := Subsingleton.elim a 0
    simp [Fintype.sum_sum_type, apply_ite (List.count (0 : Fin 1)), Finset.sum_add_distrib]

end ChordWord

namespace ChordSeries

open FramedChordSpace

/-- The series `u i j` consisting of one diagram, a single chord that connects the strands `i`
and `j`.



-/
def singleChord (i j : Fin m) : ChordSeries R m :=
  mk fun n =>
    if h : n = 1 then degreeCast h.symm (ofDiagram R (.mk (ChordWord.singleChord i j))) else 0

theorem component_singleChord (i j : Fin m) :
    component R m 1 (singleChord i j) = ofDiagram R (.mk (ChordWord.singleChord i j)) := by
  simp [singleChord]

theorem component_singleChord_of_ne (i j : Fin m) {n : ℕ} (h : n ≠ 1) :
    component R m n (singleChord i j) = 0 := by
  simp [singleChord, h]

theorem component_zero_singleChord (i j : Fin m) :
    GradedCompletion.component 0 (singleChord (R := R) i j) = 0 := by
  rw [← lof_component, component_singleChord_of_ne i j zero_ne_one, map_zero]

end ChordSeries

end Canon.FiniteType

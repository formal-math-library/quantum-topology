import Canon.Other.Proofs.FiniteType.ChordDiagram

/-!
# The two chord words with two chords on the circle
-/

namespace Canon.FiniteType.TwoChords

/-- Two crossing chords. -/
def crossed : ChordWord Skeleton.circle (Fin 2) where
  word _ := [0, 1, 0, 1]
  count_eq_two := by decide

/-- Two chords which do not cross. -/
def parallel : ChordWord Skeleton.circle (Fin 2) where
  word _ := [0, 0, 1, 1]
  count_eq_two := by decide

end Canon.FiniteType.TwoChords

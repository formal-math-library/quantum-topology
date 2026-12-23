import Canon.Lemmas.StrandChord.EvenAssociator
import Canon.Published3.StrandChord.MirrorImage

/-!
# The sign change of chord diagrams

The proofs on even associators change the sign of the chord diagrams with an odd number of chords.
This is the mirror image operation on chord diagrams, in the algebra and in its completion.
-/

namespace Published3.Links

open StrandChord

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The sign change is the mirror image operation. -/
theorem parity_eq_chordMirror : ChordAlgebra.parity R ι = (chordMirror R ι : _ →ₐ[R] _) := rfl

/-- The sign change of formal sums is the mirror image operation on the completed algebra. -/
theorem parity_eq_completedChordMirror :
    CompletedChordAlgebra.parity R ι = (completedChordMirror R ι : _ →ₐ[R] _) := rfl

end Published3.Links

import Canon.Lemmas.Supplements.CobordismAction.StrandDatum

/-!
# The strands and beads of a standard cell

A standard cell with `len i` gaps in the direction `i` has one line for every gap in the first two
directions.  Its gaps in the third direction are the beads on this line, and the intervals between
them are its strands.

## Main definitions

* `Supplements.GapStrand len`, `Supplements.GapBead len`: the strands and the beads.
* `Supplements.gapDatum len`: the singularity datum with these labels.
-/

open CobordismSingularities

noncomputable section

namespace Supplements

/-- The strands of a standard cell: a gap in the first two directions and an interval of the
third one. -/
abbrev GapStrand (len : Fin 3 → ℕ) : Type := (Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1)

/-- The beads of a standard cell: a gap in each direction. -/
abbrev GapBead (len : Fin 3 → ℕ) : Type := (Fin (len 0) × Fin (len 1)) × Fin (len 2)

/-- The framed singularity datum of the strands and beads of a standard cell: a bead lies on the
strands in the intervals below and above its gap. -/
def gapDatum (len : Fin 3 → ℕ) : SingularityDatum 3 3 :=
  strandDatum (V := GapStrand len) (E := GapBead len) (fun e => (e.1, e.2.castSucc))
    fun e => (e.1, e.2.succ)

end Supplements

import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CirclePairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.JoinColours
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand

/-!
# A colour beside strands

A link is cut into pieces, a surgery circle being one piece of its own: on the pieces it is a
colour beside strands.

## Main definitions

* `SkeinStructure.LoopExpansion.besideColour T`: the colour `none` beside the strands `some t`.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {T : Type}

/-- The kinds of a colour `none` beside strands `some t`. -/
abbrev besideColour (T : Type) : Option T → SiteKind :=
  Beads.withColour fun _ : T => SiteKind.interval

/-- The pieces other than the colour are strands. -/
theorem besideColour_some {T : Type} (t : T) : besideColour T (some t) = SiteKind.interval :=
  rfl

/-- The piece `none` is a colour. -/
theorem besideColour_none (T : Type) : besideColour T none = SiteKind.asterisk :=
  rfl

end SkeinStructure.LoopExpansion

end

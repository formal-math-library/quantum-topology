/-
The number of dotted unknots of a diagram.
-/
import Canon.Kirby.TangleCategory

/-!
# Dotted unknots of a diagram

## Main definitions

* `StatementNotions.numDots D`: the number of dotted unknots of the diagram `D`.
-/

open Kirby

namespace StatementNotions

/-- The number of dotted unknots of a diagram. -/
def numDots : {a b : ℕ} → KirbyDiagram a b → ℕ
  | _, _, .comp D E => numDots D + numDots E
  | _, _, .tensor D E => numDots D + numDots E
  | _, _, .ring _ => 1
  | _, _, _ => 0

end StatementNotions

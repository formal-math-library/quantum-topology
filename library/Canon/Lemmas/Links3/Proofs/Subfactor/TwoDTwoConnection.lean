import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Connection
import Canon.Lemmas.Links3.Proofs.Subfactor.ConnectionSquare

/-!
# The connection of the 2D2 pair

The connection between the two principal graphs of the 2D2 subfactor is given by a table on its
eighteen vertical edges. It is a biunitary connection in the official sense.

## Main result

* `Published3.Links.TwoDTwoConnection.isBiunitary`: the values of the table are biunitary.
-/

namespace Published3.Links.TwoDTwoConnection

open FarTopology.Subfactor.TwoDTwo

/-- Different vertical edges have different ends. -/
theorem injective_ends : Function.Injective fun e => (conn.s e, conn.t e) := by
  change Function.Injective fun e => (upper e, lower e)
  decide +kernel

/-- **The connection is biunitary**: the values of the connection on the cells of the square between
the two principal graphs are a biunitary connection in the official sense. -/
theorem isBiunitary :
    (ConnectionSquare.square conn).IsBiunitary (ConnectionSquare.cells conn) :=
  ConnectionSquare.isBiunitary injective_ends

end Published3.Links.TwoDTwoConnection

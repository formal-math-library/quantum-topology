import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Tabulations
import Canon.Lemmas.Links3.Proofs.Subfactor.ConnectionSquare

/-!
# The connection of the spoke graph with the cyclic group

The connection from the graph with four arms of length three, whose ends form the cyclic group of
order four, to its lower graph is given by a table. It is a biunitary connection in the official
sense.

## Main result

* `Published3.Links.CyclicConnection.isBiunitary`: the values of the table are biunitary.
-/

namespace Published3.Links.CyclicConnection

open FarTopology.Subfactor.Cyclic

/-- Different vertical edges have different ends. -/
theorem injective_ends : Function.Injective fun e => (conn.s e, conn.t e) := by
  have h : ∀ e e' : Fin connTable.m, connTable.ends e = connTable.ends e' → e = e' := by
    decide +kernel
  exact fun e e' he =>
    h e e' (Prod.ext (congrArg (fun p => p.1.1) he) (congrArg (fun p => p.2.1) he))

/-- **The connection is biunitary**: the values of the connection on the cells of the square between
the two graphs are a biunitary connection in the official sense. -/
theorem isBiunitary :
    (ConnectionSquare.square conn).IsBiunitary (ConnectionSquare.cells conn) :=
  ConnectionSquare.isBiunitary injective_ends

end Published3.Links.CyclicConnection

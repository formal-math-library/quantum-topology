import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Tabulations
import Canon.Lemmas.Links3.Proofs.Subfactor.ConnectionSquare

/-!
# The connection of the spoke graph with the Klein group

The connection from the graph with four arms of length three, whose ends form the Klein group, to
its lower graph is given by a table. It is a biunitary connection in the official sense.

## Main result

* `Published3.Links.KleinConnection.isBiunitary`: the values of the table are biunitary.
-/

namespace Published3.Links.KleinConnection

open FarTopology.Subfactor FarTopology.Subfactor.Klein

/-- The ends of the vertical edges are pairwise different. -/
theorem injective_ends : Function.Injective fun e => (conn.s e, conn.t e) := by
  have h : ∀ e e' : Fin connTable.m, connTable.ends e = connTable.ends e' → e = e' := by
    decide +kernel
  exact fun e e' he =>
    h e e' (Prod.ext (congrArg (fun p => p.1.1) he) (congrArg (fun p => p.2.1) he))

/-- **The connection of the table is biunitary**: its values on the cells of the square between the
two spoke graphs are a biunitary connection in the official sense. -/
theorem isBiunitary :
    (ConnectionSquare.square
      (ConnTable.conn (hG := upper_check) (hH := lower_check) connTable_check rfl)).IsBiunitary
      (ConnectionSquare.cells
        (ConnTable.conn (hG := upper_check) (hH := lower_check) connTable_check rfl)) :=
  ConnectionSquare.isBiunitary injective_ends

end Published3.Links.KleinConnection

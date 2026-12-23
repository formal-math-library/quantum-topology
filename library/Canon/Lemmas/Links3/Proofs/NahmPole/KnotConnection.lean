/-
The connection of a potential along a knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Fields
import Canon.Published3.NahmPole.KnotAnsatz

/-!
# The connection of a potential along a knot

The proofs differentiate the potential in the Frobenius norm of matrices, the official connection in
the topology of the entries.  The two derivatives are the same.

## Main results

* `Published3.Links.KnotConnection.knotConnection_eq`
-/

namespace Published3.Links.KnotConnection

/-- **The connections agree**, for every potential. -/
theorem knotConnection_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Q : KapustinWitten.Coord → Matrix n n ℂ) :
    KapustinWitten.knotConnection Q = knotConnection Q :=
  rfl

end Published3.Links.KnotConnection

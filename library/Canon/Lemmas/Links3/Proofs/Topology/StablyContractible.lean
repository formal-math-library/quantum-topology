import Canon.Lemmas.StatementNotions.KhovanovFlow.StableCone
import Canon.Published3.Topology.StablyContractible

/-!
# Stably contractible spaces

The proofs on Khovanov flow categories and the official notion say the same of a pointed space: it
is stably homotopy equivalent to a point.

## Main result

* `Published3.Links.StablyContractible.isStablyContractible_iff`.
-/

namespace Published3.Links.StablyContractible

/-- **Stably contractible spaces.** The two notions agree. -/
theorem isStablyContractible_iff (X : PointedTopCat) :
    IsStablyContractible X ↔ StatementNotions.KhovanovFlow.StablyContractible X :=
  Iff.rfl

end Published3.Links.StablyContractible

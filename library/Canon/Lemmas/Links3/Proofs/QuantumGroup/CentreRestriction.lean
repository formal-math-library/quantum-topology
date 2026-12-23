import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSLComodules
import Canon.Published3.QuantumGroup.OqSLWeight

/-!
# The restriction of functions on quantum `SL(n)` to the centre

The two presentations of the quantum coordinate algebra of `SL(n)` have the same restriction to the
centre.

## Main results

* `centerRestriction_eq`: the two restrictions agree on every function.
-/

noncomputable section

universe u

namespace Published3.Links.CentreRestriction

variable {k : Type u} [Field k] (n : ℕ) [NeZero n] (q : kˣ)

/-- **The restriction to the centre** takes the same value on a function in either presentation. -/
theorem centerRestriction_eq (x : Canon.CoordinateSL n q) :
    OqSL.centerRestriction q n (CoordinateSL.bialgHom n q x) =
      Canon.CoordinateSL.centralBialgHom n q x :=
  CoordinateSL.centerMap_bialgHom n q x

end Published3.Links.CentreRestriction

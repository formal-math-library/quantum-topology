/-
The ground ring of the proofs on p-DG algebras as the official p-DG algebra.
-/
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Published3.PDG.Ground

/-!
# The ground ring as a p-DG algebra

The proofs on p-DG algebras use the ground ring as a p-DG algebra and the structure map from it to
any other one.  They are the official ones.

## Main results

* `Published3.Links.PDG.Ground.alg_eq`, `unitHom_eq`
-/

namespace Published3.Links.PDG.Ground

variable (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] (δ : ℤ)

/-- The ground ring of the proofs is the official one. -/
theorem alg_eq : _root_.PDG.Ground.alg k p δ = Published3.PDG.ground k p δ := rfl

variable {k p δ}

/-- The structure map of the proofs is the official one. -/
theorem unitHom_eq (A : _root_.PDG.Alg k p δ) :
    _root_.PDG.Ground.unitHom A = Published3.PDG.structureMap A := rfl

end Published3.Links.PDG.Ground

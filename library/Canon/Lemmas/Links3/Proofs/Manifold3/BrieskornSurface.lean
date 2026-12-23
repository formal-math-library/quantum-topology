import Canon.Lemmas.Manifold3.Brieskorn.Lift
import Canon.Published3.Manifold3.BrieskornSurface

/-!
# The Brieskorn surface without its singular point

The proofs on Brieskorn manifolds scale the nonzero vectors of the surface `∑ zᵢ^pᵢ = 0` to the unit
sphere.  Their set is the Brieskorn surface without the origin.

## Main result

* `Published3.Links.BrieskornSurface.surfaceCone_eq`: the two sets are equal.
-/

namespace Published3.Links.BrieskornSurface

/-- **The surfaces agree.** The nonzero vectors on the surface of the exponents `p` are the points
of the Brieskorn surface other than the origin. -/
theorem surfaceCone_eq (p : Fin 3 → ℕ) : Manifold3.surfaceCone p = brieskornSurface p \ {0} :=
  Set.ext fun _ => and_comm

end Published3.Links.BrieskornSurface

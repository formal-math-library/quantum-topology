/-
The outgoing boundaries in the total space of a family of surfaces.
-/
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceFamily
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The outgoing boundaries in the total space of a family of surfaces

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.outgoingPart`: the outgoing collars in the total space.
* `StatementNotions.OpenModuli.SurfaceFamily.degree`: the Euler characteristic relative to them.
-/

open AlgebraicTopology ChainFactorization Module

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ}

/-- The outgoing collars in the total space of a family of surfaces. -/
def outgoingPart (X : SurfaceFamily α β n) : Set (ExtendedSimplex n × X.carrier) :=
  {q | ∃ k z, X.outgoing k q.1 z = q.2}

/-- The Euler characteristic of the surfaces less the number of outgoing open boundaries. -/
def degree (X : SurfaceFamily α β n) : ℤ :=
  finrank ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 0) -
    finrank ℤ (relativeCohomology ℤ _ ℤ X.outgoingPart 1)

end SurfaceFamily

end StatementNotions.OpenModuli

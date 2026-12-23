import Canon.Other.Proofs.FiniteType.Jacobi.BaseChange
import Canon.Other.Proofs.FiniteType.LMO.Omega
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The LMO invariant

The degree `n` parts of the invariants `Ω_n` of a closed oriented three-manifold form a series of
rational combinations of trivalent graphs, with the empty graph in degree zero.
-/

noncomputable section

namespace Canon

open FiniteType

/-- `z` is the LMO invariant `Ω(M) = 1 + ∑ₙ Ω_n(M)^{(n)}` of the closed oriented three-manifold
`M`, by its parts `z n` of degree `n`: the rational combinations of trivalent graphs with `2n`
vertices whose complexification is the degree `n` part of `Ω_n` of one framed link presenting `M`,
and `1` in degree zero.


-/
def ClosedOrientedManifold.IsLMOInvariant (M : ClosedOrientedManifold 3)
    (z : ℕ → TrivalentSpace ℚ) : Prop :=
  z 0 = 1 ∧ ∃ L : SpatialFramedLink, L.IsSurgeryPresentation M.orientation ∧
    ∀ n, 1 ≤ n → ∃ x : TruncatedTrivalentAlgebra ℂ n, LMO.IsOmega n L x ∧
      JacobiModule.mapCoeff (algebraMap ℚ ℂ) (z n) =
        TruncatedTrivalentAlgebra.component ℂ n n x

end Canon

/-
Continuous families of piecewise-linear homeomorphisms in dimension one.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Contraction
import Canon.Lemmas.StatementNotions.ContinuousFamilies.NearMapsDimensionOne

/-!
# Continuous families of homeomorphisms in dimension one

On a compact one-dimensional manifold the piecewise-linear families of homeomorphisms carry the
homology of the space of all its piecewise-linear homeomorphisms that fix the boundary.

## Main results

* `PLBlob.quasiIso_homeoChainsInclusion_of_dimension_one`: the inclusion of `homeoChains` in all
  singular chains is a quasi-isomorphism.
-/

universe w

namespace PLBlob

/-- **Dimension one.**  On a compact one-dimensional manifold the inclusion of the chains on
piecewise-linear families of homeomorphisms into all singular chains on the space of
piecewise-linear homeomorphisms, with the compact-open topology, is a quasi-isomorphism. -/
theorem quasiIso_homeoChainsInclusion_of_dimension_one (X : Manifold 1) (K : Type w) [CommRing K] :
    QuasiIso (homeoChainsInclusion K X) :=
  have ⟨N⟩ := exists_nearContraction X
  N.quasiIso_homeoChainsInclusion K

end PLBlob

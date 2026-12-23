/-
Ohtsuki's filtration of the free module on the integral homology 3-spheres, by the least number of
components of an algebraically split unit-framed link.
-/
import Canon.Manifold3.FiniteType
import Mathlib.Order.CompleteLattice.Basic

/-!
# Ohtsuki's filtration

## Main definitions

* `Manifold3.asFiltrationFrom R k`: the span of the alternating sums over the algebraically
  split unit-framed links with at least `k` components.
-/

noncomputable section

namespace Manifold3

/-- **Ohtsuki's filtration** `F_k` of the free `R`-module on the integral homology 3-spheres: the
submodule spanned by the alternating sums `[M, L]` of the algebraically split unit-framed links
`L` with at least `k` components in integral homology spheres `M`, that is the sum of the
submodules `Manifold3.asFiltration R j` with `j ≥ k`.  It decreases from the whole module at
`k = 0`.

See more: ohtsuki-problems-invariants p.145
See more: garoufalidis-ohtsuki-finite-type-3 p.4
Convention: `k` is the least number of components, so the index is Ohtsuki's, without the shift by one of the second page; asking at least `k` components gives the same submodule as asking exactly `k`. -/
def asFiltrationFrom (R : Type*) [CommRing R] (k : ℕ) :
    Submodule R (HomologySphereClass →₀ R) :=
  ⨆ j ≥ k, asFiltration R j

end Manifold3

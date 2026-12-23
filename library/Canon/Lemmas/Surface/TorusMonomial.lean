/-
Linear automorphisms of the torus are smooth.
-/
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Torus.Automorphism

/-!
# Linear automorphisms of the torus are smooth

## Main results

* `Torus.contMDiff_monomialHomeo`
-/

open scoped Manifold ContDiff
open Topology

namespace Torus

/-- The homeomorphism of the torus attached to an invertible integer matrix is a smooth map. -/
theorem contMDiff_monomialHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (monomialHomeo A) :=
  contMDiff_linMap _ _ _ _

end Torus

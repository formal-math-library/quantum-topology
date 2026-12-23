import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Models.ChainSurface.SphereZero
import Canon.Topology.MappingClassGroup.StandardSurface

/-!
# The two standard surfaces of a genus

## Main results

* `StandardSurface.nonempty_homeomorph_standard`: the connected sum of `g` tori in a row is
  homeomorphic to the standard surface of genus `g` in `ℝ³`.
-/

/-- The connected sum of `g` tori in a row is homeomorphic to the standard surface of genus `g` in
`ℝ³`. -/
theorem StandardSurface.nonempty_homeomorph_standard (g : ℕ) :
    Nonempty ((StandardSurface g).carrier ≃ₜ Surface.standard g) :=
  FloerAnalysis.SmallGenus.nonempty_homeomorph_standard <| match g with
    | 0 => TorusChain.Zero.isOfType_zero
    | g + 1 => TorusChain.Genus.isOfType_succ g

import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Band.Surgery

/-!
# The end of an ambient isotopy of `ℝ³`

A proof about surgery along bands uses the homeomorphism of `ℝ³` at the end of an ambient isotopy.
It is the diffeomorphism at time `1` of the official ambient isotopy.
-/

open scoped Manifold ContDiff

namespace Published3.Links.AmbientIsotopy

/-- **The end of an ambient isotopy** of `ℝ³`, as a homeomorphism, is the diffeomorphism at time `1`
of the official ambient isotopy. -/
theorem endHomeomorph_eq (ψ : Canon.AmbientIsotopy) :
    ψ.endHomeomorph = ((official ψ).stage 1).toHomeomorph := rfl

end Published3.Links.AmbientIsotopy

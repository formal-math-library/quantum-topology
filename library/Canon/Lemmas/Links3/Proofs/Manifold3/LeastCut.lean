import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Published3.Manifold3.JSJSurface

/-!
# Least cuts along tori

The proofs cut a 3-manifold with boundary along a surface that consists of the tori of a
decomposition without superfluous tori. These surfaces are the official unions of the JSJ tori.

## Main result

* `Published3.Links.LeastCut.isLeastCut_iff_isJSJSurface`
-/

open scoped Manifold

namespace Published3.Links.LeastCut

/-- **Least cuts.** A cut is least exactly when its surface is the union of the JSJ tori. -/
theorem isLeastCut_iff_isJSJSurface {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {C : Canon.TwoSidedCut M} :
    UniversalPairing.IsLeastCut C ↔ IsJSJSurface (𝓡∂ 3) C.surface := by
  refine exists_congr fun 𝒯 => ?_
  rw [Set.minimal_iff_forall_ssubset, and_assoc, eq_comm (a := C.surface)]

end Published3.Links.LeastCut

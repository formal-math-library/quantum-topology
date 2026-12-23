import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The linking matrix is symmetric

Linking numbers do not depend on the order of the two curves.
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- The linking matrix of a framed link is symmetric. -/
theorem isSymm_linkingMatrix (L : SpatialFramedLink) : L.linkingMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [linkingMatrix, dif_neg h, dif_neg (Ne.symm h)]
    exact linkingNumber_comm (L.toLink.areDisjointLoops h)

end Canon.SpatialFramedLink

end

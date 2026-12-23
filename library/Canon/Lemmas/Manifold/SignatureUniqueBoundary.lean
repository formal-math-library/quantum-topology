/-
A compact manifold with boundary has at most one signature.
-/
import Canon.Lemmas.Manifold.SignatureUniqueCorners

/-!
# The signature of a compact manifold with boundary is unique

This is the case of the half-space of the uniqueness for manifolds with corners.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {o : Orientation (𝓡∂ (m + 1)) W} {k : ℕ}

/-- **A compact manifold with boundary has at most one signature.** -/
theorem IsSignature.eq_of_halfSpace {s s' : ℤ} (h : IsSignature k o s) (h' : IsSignature k o s') :
    s = s' :=
  h.eq_of_corners h'

end Manifold

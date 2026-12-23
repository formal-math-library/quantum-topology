/-
Equality of tangent vectors, read in the model space.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Equality of tangent vectors

Two tangent vectors of a manifold are equal if their base points are, and their values in the model
space.  The second equality is one in the model space itself: equalities in the tangent space at one
of the two points are much dearer to check.

## Main result

* `Manifold.tangentBundle_ext`
-/

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Tangent vectors with the same base point and the same value in the model space are equal. -/
theorem tangentBundle_ext {v w : TangentBundle I M} (h : v.proj = w.proj) (h' : @Eq E v.2 w.2) :
    v = w :=
  Bundle.TotalSpace.ext h (heq_of_eq h')

end Manifold

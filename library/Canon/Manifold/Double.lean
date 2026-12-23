import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The double of a manifold with boundary

The double of an oriented manifold with boundary `M` is the oriented manifold `M ∪ (-M)` obtained
from `M` and a second copy of `M`, with the reversed orientation, by identifying the two copies of
each boundary point.  Being a double is a predicate on a pair of maps `j₀ j₁ : M → N` into an
oriented manifold `N`: the two maps embed the two copies, `N` is their union, the copies meet
exactly along the boundary, the first map preserves orientation and the second reverses it.
A boundaryless `M` has the disjoint union of `M` and `-M` as its double.

## Main definitions

* `Manifold.IsGluedDouble I j₀ j₁`: the maps `j₀ j₁ : M → N` exhibit the space `N` as two copies
  of `M` glued along the boundary; this is the double without orientations.
* `Manifold.IsDouble oM oN j₀ j₁`: the maps `j₀ j₁ : M → N` exhibit the oriented manifold
  `(N, oN)` as the double of the oriented manifold `(M, oM)`.
-/

open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H']

/-- The maps `j₀ j₁ : M → N` exhibit the space `N` as two copies of the manifold with boundary
`M` (modelled on `I`) glued along the boundary by the identity: both maps are closed embeddings,
their images cover `N`, and a point of the first copy is identified with a point of the second
copy exactly when the two are the same boundary point of `M`.  For a boundaryless `M` the space
`N` is the disjoint union of two copies. -/
def IsGluedDouble (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {N : Type*} [TopologicalSpace N] (j₀ j₁ : M → N) : Prop :=
  Topology.IsClosedEmbedding j₀ ∧ Topology.IsClosedEmbedding j₁ ∧
    range j₀ ∪ range j₁ = univ ∧
    ∀ x y : M, j₀ x = j₁ y ↔ x = y ∧ x ∈ I.boundary M

variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]

/-- The maps `j₀ j₁ : M → N` exhibit the oriented manifold `(N, oN)` as the **double**
`M ∪ (-M)` of the oriented manifold with boundary `(M, oM)`: the manifold `N` is two copies of
`M` glued along the boundary by the identity, the first copy embedded by `j₀`, which preserves
orientation, and the second by `j₁`, which reverses it.  So the second copy is `M` with the
reversed orientation, and for a boundaryless `M` the double is the disjoint union of `M` and
`-M`.

See more: detcherry-kalfagianni-yang-tv-volume p.11
Convention: a predicate on the inclusions of the two copies; preserving or reversing orientation includes that the differential is an isomorphism at every point, boundary points included. -/
def IsDouble (oM : Orientation I M) (oN : Orientation I' N) (j₀ j₁ : M → N) : Prop :=
  IsGluedDouble I j₀ j₁ ∧ oM.Preserves oN j₀ ∧ oM.Reverses oN j₁

end Manifold

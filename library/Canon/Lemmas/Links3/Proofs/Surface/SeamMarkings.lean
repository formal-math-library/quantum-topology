import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Surface.GraphMarking.Support
import Canon.Surface.MarkingComplex

/-!
# Markings by seams which agree outside a subsurface

A pants decomposition with seams is the same as a marking by graphs whose standard graphs are the
triangles in the pair of pants. Two pants decompositions with seams agree outside a subsurface
exactly when the markings by graphs do.

## Main results

* `Published3.Links.agreeOutside_iff`
-/

open scoped Manifold ContDiff
open Surface

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-- On a surface of genus `g` with `n` boundary circles, `2 g + n > 2`, two pants decompositions
with seams agree outside `U` exactly when the markings by triangles which they are agree outside
`U`. -/
theorem agreeOutside_iff (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) (U : Set S)
    (M M' : Surface.Marking X) :
    Surface.Marking.AgreeOutside U M M' ↔ FurtherTheory.Marking.AgreeOutside U
      (FurtherTheory.Marking.seamEquiv hS hgn M) (FurtherTheory.Marking.seamEquiv hS hgn M') :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, rfl⟩,
    fun ⟨h1, h2, h3, h4, h5, _⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

end Published3.Links

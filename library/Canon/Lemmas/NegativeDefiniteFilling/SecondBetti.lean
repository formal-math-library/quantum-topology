/-
The second Betti number of a filling of a rational homology sphere.
-/
import Canon.FloerAnalysis.RelativeClass
import Canon.Lemmas.SingularCohomology.FreeRank

/-!
# The second Betti number of a filling

When the rational classes of degree two of a compact four-manifold lift uniquely relative to the
boundary, the rational classes relative to the boundary form a space whose dimension is the rank
of the second integral cohomology: the intersection form is a form in `b₂` variables.

## Main results

* `FloerAnalysis.finite_relativeCohomology_boundary`
* `FloerAnalysis.finrank_relativeCohomology_boundary`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Module

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The classes relative to the boundary form a space of finite dimension when they are those of
the manifold. -/
theorem finite_relativeCohomology_boundary
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    Module.Finite ℚ (relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) X
  have := hN.finite_singularCohomologyB_rat 2
  exact Module.Finite.of_injective _ hb.1

/-- The classes relative to the boundary form a space of dimension `b₂`, the rank of the second
integral cohomology, when they are those of the manifold. -/
theorem finrank_relativeCohomology_boundary
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    finrank ℚ (relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) =
      finrank ℤ (singularCohomologyB ℤ X ℤ 2) := by
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq]
  exact (finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) X 1).symm

end FloerAnalysis

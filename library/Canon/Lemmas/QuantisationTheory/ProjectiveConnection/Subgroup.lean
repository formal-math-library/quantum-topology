/-
The projective connection depends on the subgroup on which it is normalised.
-/
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TorusConnection

/-!
# The projective connection depends on the subgroup

On the torus the bidifferentials normalised on the two circles differ by a multiple of the square
of the holomorphic form, and so do their projective connections.

## Main results

* `QuantisationTheory.ProjectiveConnection.exists_series_ne`: two Lagrangian subgroups of one
  surface with different series in one coordinate.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface BordismB.SphereTorus FarTopology.ConformalBlocks
  Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.ProjectiveConnection

/-- **The projective connection depends on the subgroup**: for some complex structure of the torus,
some point and some coordinate there, the series normalised on the subgroups of the two circles
differ. -/
theorem exists_series_ne :
    ∃ (C : ComplexStructure BordismB.flatTorus) (x : BordismB.flatTorus.carrier)
      (ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ) (s t : LaurentSeries ℂ),
      letI := C.chartedSpace
      IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ}) x ξ s ∧
        IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
          x ξ t ∧ s ≠ t := by
  obtain ⟨c, τ, V, ℓ, σ, σ', -, -, hσ, hσ', hne⟩ :=
    TorusConnection.exists_motion_residue_ne fun _ => planeRay 0
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨(c τ).complexStructure, (c τ).point i, (c τ).insertion.coord i, σ i, σ' i, hσ i, hσ' i,
    fun e => hi ?_⟩
  rw [e, sub_self, zero_mul, HahnSeries.coeff_zero]

end QuantisationTheory.ProjectiveConnection

end

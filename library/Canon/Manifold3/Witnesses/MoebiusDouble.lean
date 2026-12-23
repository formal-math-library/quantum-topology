/-
The boundary of a tubular neighbourhood of the Möbius band: a tubular boundary and a proper,
two-sided, boundary-incompressible surface.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.TubularBoundary
import Canon.Manifold3.Witnesses.MoebiusBand
import Canon.Lemmas.Manifold3.MoebiusDouble

/-!
# The orientable double of the Möbius band

The Möbius band `Manifold3.moebiusBand` in the open solid torus `ℂ × Circle` is one-sided. The
surface `Manifold3.moebiusDouble`, an open annulus that winds twice around the solid torus, is
the boundary of a tubular neighbourhood of the band
(`isTubularBoundary_moebiusBand_moebiusDouble`). It is a proper `2`-dimensional submanifold
(`isProperSubmanifold_moebiusDouble`) and, the open solid torus having no boundary, it is
boundary-incompressible (`isBoundaryIncompressible_moebiusDouble`). With the injectivity of its
fundamental groups (`Canon.Lemmas.Manifold3.MoebiusRetract`), these are the conditions that make
the band an essential one-sided surface. Unlike the band, the surface `moebiusDouble` is
two-sided (`isTwoSided_moebiusDouble`).
-/

open Set

namespace Manifold3

/-- The surface `moebiusDouble` is the boundary of a tubular neighbourhood of the Möbius band
in the open solid torus: the involution is the reflection in the band, and the segments are the
normal segments from the surface to the band. -/
theorem isTubularBoundary_moebiusBand_moebiusDouble :
    IsTubularBoundary moebiusBand moebiusDouble :=
  ⟨moebiusDoubleSwap, moebiusDoubleRetract, continuous_moebiusDoubleSwap, moebiusDoubleSwap_ne,
    continuous_moebiusDoubleRetract, isClosedMap_moebiusDoubleRetract, moebiusDoubleRetract_one,
    moebiusDoubleRetract_eq_iff, range_moebiusDoubleRetract_zero,
    frontier_range_moebiusDoubleRetract, exists_outerCollar_moebiusDouble⟩

/-- The surface `moebiusDouble` has a flat chart at each of its points. -/
theorem hasFlatChartAt_moebiusDouble {x : ℂ × Circle} (hx : x ∈ moebiusDouble) :
    TopManifold.HasFlatChartAt 3 2 moebiusDouble x := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_flat_chart_moebiusDouble hx
  exact ⟨Φ, hxΦ, by rw [coordPlane_three_two]; exact hΦ⟩

/-- The surface `moebiusDouble` is a proper `2`-dimensional submanifold of the open solid
torus. -/
theorem isProperSubmanifold_moebiusDouble : TopManifold.IsProperSubmanifold 3 2 moebiusDouble :=
  ⟨by norm_num, isClosed_moebiusDouble, fun _ hx => Or.inl (hasFlatChartAt_moebiusDouble hx)⟩

/-- The surface `moebiusDouble` is boundary-incompressible relative to the empty subset of the
open solid torus: there is no path with end points in it to test. -/
theorem isBoundaryIncompressibleRel_empty_moebiusDouble :
    IsBoundaryIncompressibleRel (∅ : Set (ℂ × Circle)) moebiusDouble :=
  fun _ _ _ hx => absurd hx (Set.notMem_empty _)

/-- The surface `moebiusDouble` is boundary-incompressible in the open solid torus, whose
boundary is empty. -/
theorem isBoundaryIncompressible_moebiusDouble : IsBoundaryIncompressible moebiusDouble :=
  isBoundaryIncompressible_of_boundary_eq_empty boundary_complex_circle _

/-- The surface `moebiusDouble` has a bicollar neighbourhood in the open solid torus; the
boundary condition is taken relative to the empty subset. -/
theorem isTwoSidedRel_empty_moebiusDouble :
    IsTwoSidedRel (∅ : Set (ℂ × Circle)) moebiusDouble :=
  moebiusDouble_twoSided

/-- The surface `moebiusDouble` is two-sided in the open solid torus, whose boundary is empty,
while the Möbius band that it doubles is not. -/
theorem isTwoSided_moebiusDouble : IsTwoSided moebiusDouble := by
  rw [IsTwoSided, boundary_complex_circle]
  exact isTwoSidedRel_empty_moebiusDouble

/-- The surface `moebiusDouble`, an open annulus, is a surface without boundary. -/
theorem boundary_moebiusDouble : TopManifold.boundary 2 moebiusDouble = ∅ := by
  rw [isProperSubmanifold_moebiusDouble.boundary_subtype, boundary_complex_circle,
    preimage_empty]

end Manifold3

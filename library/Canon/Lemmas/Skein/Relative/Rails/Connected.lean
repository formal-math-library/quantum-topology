/-
The boundary of a bundle of intervals over a surface reaches the zero section.
-/
import Canon.Lemmas.Manifold.IBundleBoundary

/-!
# Boundary components of a bundle of intervals over a surface

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface `F` with boundary.  If every component of `F` meets the boundary of `F`, then every
boundary point of `W` lies, inside the boundary of `W`, in the connected component of a point of
the zero section over the boundary of `F`.  This is
`Manifold.IsIBundleWithZeroSection.exists_mem_connectedComponentIn_boundary` for a base modelled
on the half plane, which is locally connected.

## Main results

* `Skein.exists_mem_connectedComponentIn_boundary`: a boundary point of the total space is
  joined, inside the boundary, to the zero section over the boundary of the surface.
-/

open Set
open scoped Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W}

/-- In a bundle of intervals with zero section `s` over a surface `F` every component of which
meets the boundary, every boundary point `y` of the total space lies, inside the boundary of the
total space, in the connected component of a point `s z` of the zero section with `z` on the
boundary of `F`. -/
theorem exists_mem_connectedComponentIn_boundary
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) {y : W}
    (hy : y ∈ I.boundary W) :
    ∃ z ∈ (𝓡∂ 2).boundary F, s z ∈ connectedComponentIn (I.boundary W) y :=
  haveI : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
  hps.exists_mem_connectedComponentIn_boundary hF hy

end Skein

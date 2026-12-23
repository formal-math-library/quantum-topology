/-
Smooth bundles of surfaces over the circle.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Smooth surface bundles over the circle

A map from a smooth 3-manifold to the circle is a smooth surface bundle when it is smoothly
locally trivial, with smooth surfaces, possibly with boundary, as fibres.

## Main definition

* `Manifold3.IsSmoothSurfaceBundle f`: the map `f` is such a bundle.
-/

open Bundle
open scoped Manifold ContDiff

namespace Manifold3

/-- The map `f` from the 3-manifold `N` to the circle is a **smooth surface bundle**: every point
of the circle has an open neighbourhood `U` and a smooth surface `F`, possibly with boundary, such
that `f` over `U` is the projection of `U × F`, by a trivialisation that is smooth in both
directions.

See more: afw-3-manifold-groups p.73
Convention: a fibration with surface fibre means a smooth locally trivial bundle; fibres may be disconnected and need not be orientable, and compactness of a fibre is not asked, as it follows from that of `N`; `N` and the fibres are not asked to be Hausdorff, and the fibres are when `N` is. -/
def IsSmoothSurfaceBundle {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] (f : N → Circle) : Prop :=
  ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
    (e : Trivialization F f), b ∈ e.baseSet ∧
    ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
    ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target

end Manifold3

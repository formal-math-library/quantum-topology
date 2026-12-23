/-
Manifolds cut along surfaces.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Data.Set.Card

/-!
# A 3-manifold cut along a surface

Cutting a compact 3-manifold `M` along a properly embedded surface `S` gives a compact manifold
`X` with a map `π : X → M`: off `S` the map is one-to-one, and over every point of `S` it has
two preimages, one for each side.  It is the completion of `M ∖ S` for its path metric.

## Main definition

* `Manifold3.IsCutAlongSurface S π`: `π : X → M` exhibits `X` as `M` cut along `S`.
-/

namespace Manifold3

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The map `π : X → M` exhibits the 3-manifold `X` as the space `M` **cut along** the surface
`S`: `X` is a compact Hausdorff 3-manifold with boundary and `π` is a continuous surjection which
is one-to-one off `π ⁻¹' S` and one-to-one near every point, sends interior points of `X` off `S`,
and has exactly two preimages over each point of `S`, one for each side of the surface.

See more: fkp-guts-surfaces-colored p.7
Convention: for a compact Hausdorff 3-manifold `M`, such as a link exterior, and a properly embedded surface `S`, such as `S_A`, the path-metric closure of `M ∖ S` has these properties, and they determine it up to a unique homeomorphism over `M`; the predicate is stated for every space `M` and set `S`. -/
def IsCutAlongSurface (S : Set M) (π : X → M) : Prop :=
  CompactSpace X ∧ TopManifold.IsTopologicalManifold 3 X ∧ Continuous π ∧
    Function.Surjective π ∧ Set.InjOn π (π ⁻¹' S)ᶜ ∧
    π ⁻¹' S ⊆ TopManifold.boundary 3 X ∧ (∀ y ∈ S, (π ⁻¹' {y}).ncard = 2) ∧
    ∀ x : X, ∃ U ∈ nhds x, Set.InjOn π U

end Manifold3

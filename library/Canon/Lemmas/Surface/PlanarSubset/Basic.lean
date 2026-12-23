/-
Planar points of subsets: interiors, circles and the union of two pieces.
-/
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Planar points and interior points

* `Surface.image_isPlanarAt_eq_interior`: in a space planar at the points of `A` the planar points
  of `A` are its interior points.
* `Surface.image_not_isPlanarAt_eq_frontier`: in a space planar at the points of a closed set the
  boundary of the set is its frontier.
-/

open Topology Set Metric Function

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- In a space planar at the points of `A` the planar points of `A` are its interior points. -/
theorem image_isPlanarAt_eq_interior {A : Set X} (h : ∀ x ∈ A, IsPlanarAt x) :
    Subtype.val '' {x : A | IsPlanarAt x} = interior A := by
  ext x
  constructor
  · rintro ⟨⟨x, hx⟩, hp, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (IsPlanarAt.mem_nhds_of_subtype hx (h x hx) hp)
  · intro hx
    exact ⟨_, IsPlanarAt.of_mem_interior hx (h x (interior_subset hx)), rfl⟩

/-- In a space planar at the points of a closed set the boundary of the set is its frontier. -/
theorem image_not_isPlanarAt_eq_frontier {A : Set X} (hA : IsClosed A)
    (h : ∀ x ∈ A, IsPlanarAt x) :
    Subtype.val '' {x : A | ¬ IsPlanarAt x} = frontier A := by
  rw [hA.frontier_eq, ← image_isPlanarAt_eq_interior h]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun ⟨z, hz, e⟩ => hy (Subtype.val_injective e ▸ hz)⟩
  · rintro ⟨hx, hn⟩
    exact ⟨⟨x, hx⟩, fun hp => hn ⟨_, hp, rfl⟩, rfl⟩

end Surface

/-
Pushing paths of a boundary-incompressible surface into its boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Topology.ArcInPath

/-!
# Paths of a boundary-incompressible surface between boundary points

Let `M` be a Hausdorff 3-manifold in which every path between two points of the boundary is
homotopic, with fixed end points, to a path in the boundary; a solid torus is an example.  In such
a manifold a properly embedded boundary-incompressible surface `S` has the following property: two
boundary points of `S` that can be joined by a path in `S` can be joined by a path in the
boundary of `S`.  So each component of `S` has at most one boundary circle.

Boundary-incompressibility speaks of the simple arcs of `S` only, so the path of `S` between the
two boundary points is first replaced by an arc inside it
(`Path.exists_injective_range_subset`).

## Main statements

* `Manifold3.exists_path_boundary_of_joined`: the path in the boundary of the surface.
* `Manifold3.mem_connectedComponentIn_boundary_of_joined`: the two points lie in the same
  component of the boundary of the surface.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- Let `S` be a properly embedded boundary-incompressible surface of the Hausdorff space `M`, and
suppose that every path of `M` between points of the boundary can be pushed into the boundary,
end points fixed.  Then two points of `S` on the boundary of `M` that are joined by a path in `S`
are joined by a path in `S` that stays on the boundary of `M`. -/
theorem exists_path_boundary_of_joined [T2Space M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSb : IsBoundaryIncompressible S)
    (hP : ∀ x y : M, x ∈ TopManifold.boundary 3 M → y ∈ TopManifold.boundary 3 M →
      ∀ α : Path x y, ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 M ∧ α.Homotopic β)
    {x y : S} (hx : (x : M) ∈ TopManifold.boundary 3 M)
    (hy : (y : M) ∈ TopManifold.boundary 3 M) (hxy : Joined x y) :
    ∃ β' : Path x y, ∀ t, (β' t : M) ∈ TopManifold.boundary 3 M := by
  have hbd : TopManifold.boundary 2 ↥S = Subtype.val ⁻¹' TopManifold.boundary 3 M :=
    hS.boundary_subtype
  by_cases hne : x = y
  · subst hne
    exact ⟨Path.refl x, fun _ => hx⟩
  obtain ⟨γ⟩ := hxy
  -- an arc inside the path, pushed into the boundary of `M`, hence into that of `S`
  obtain ⟨α, hinj, -⟩ := γ.exists_injective_range_subset hne
  obtain ⟨β, hβ, hαβ⟩ := hP x y hx hy (α.map continuous_subtype_val)
  obtain ⟨β', hβ', -⟩ := hSb.exists_homotopic_of_injective α hinj (by rw [hbd]; exact hx)
    (by rw [hbd]; exact hy) ⟨β, hβ, hαβ⟩
  refine ⟨β', fun t => ?_⟩
  have ht := hβ' t
  rwa [hbd] at ht

/-- Under the hypotheses of `Manifold3.exists_path_boundary_of_joined`, two points of `S` on the
boundary of `M` that are joined by a path in `S` lie in the same component of the boundary
`S ∩ ∂M` of the surface. -/
theorem mem_connectedComponentIn_boundary_of_joined [T2Space M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSb : IsBoundaryIncompressible S)
    (hP : ∀ x y : M, x ∈ TopManifold.boundary 3 M → y ∈ TopManifold.boundary 3 M →
      ∀ α : Path x y, ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 M ∧ α.Homotopic β)
    {x y : S} (hx : (x : M) ∈ TopManifold.boundary 3 M)
    (hy : (y : M) ∈ TopManifold.boundary 3 M) (hxy : Joined x y) :
    (y : M) ∈ connectedComponentIn (S ∩ TopManifold.boundary 3 M) x := by
  obtain ⟨β', hβ'⟩ := exists_path_boundary_of_joined hS hSb hP hx hy hxy
  have hsub : range (fun t => (β' t : M)) ⊆ S ∩ TopManifold.boundary 3 M := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(β' t).2, hβ' t⟩
  have hpre : IsPreconnected (range fun t => (β' t : M)) :=
    isPreconnected_range (continuous_subtype_val.comp β'.continuous)
  exact hpre.subset_connectedComponentIn ⟨0, by simp⟩ hsub ⟨1, by simp⟩

end Manifold3

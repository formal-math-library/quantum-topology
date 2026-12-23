/-
The components of a surface, as spaces.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components of surfaces

The incompressibility of a surface given by a map `f : F → M` looks at the components of `F`,
that of a subset `S` of `M` at the sets `connectedComponentIn S x`.  These are the homeomorphisms
and the boundary comparison that pass between the two.

* `Manifold3.connectedComponentHomeomorph e x`: a homeomorphism carries components to components.
* `Manifold3.connectedComponentSelfHomeomorph x`: the only component of a preconnected space is
  the whole space.
* `Manifold3.connectedComponentSubtypeHomeomorph x`: the component of `x` in the subspace `S` is
  `connectedComponentIn S x`.
* `Manifold3.mem_boundary_connectedComponentIn_iff`: on a surface a component has the boundary
  points of the surface that lie on it.
-/

open Set Topology

namespace Manifold3

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries the component of a point to the component of its image. -/
theorem image_connectedComponent_homeomorph (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) := by
  refine (e.continuous.image_connectedComponent_subset x).antisymm fun y hy =>
    ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  have h := e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem _ hy)
  rwa [e.symm_apply_apply] at h

/-- The homeomorphism of components induced by a homeomorphism of spaces. -/
def connectedComponentHomeomorph (e : X ≃ₜ Y) (x : X) :
    connectedComponent x ≃ₜ connectedComponent (e x) :=
  (e.image (connectedComponent x)).trans
    (Homeomorph.setCongr (image_connectedComponent_homeomorph e x))

@[simp]
theorem connectedComponentHomeomorph_apply (e : X ≃ₜ Y) (x : X) (y : connectedComponent x) :
    (connectedComponentHomeomorph e x y : Y) = e y :=
  rfl

/-- The component of a point of a preconnected space is the whole space. -/
def connectedComponentSelfHomeomorph [PreconnectedSpace X] (x : X) : connectedComponent x ≃ₜ X :=
  (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
    (Homeomorph.Set.univ X)

/-- The component of a point in the subspace `S` is the component in `S` of that point, as a
subspace of the ambient space. -/
noncomputable def connectedComponentSubtypeHomeomorph {S : Set X} (x : S) :
    connectedComponent x ≃ₜ connectedComponentIn S (x : X) :=
  (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)

@[simp]
theorem connectedComponentSubtypeHomeomorph_apply {S : Set X} (x : S) (y : connectedComponent x) :
    (connectedComponentSubtypeHomeomorph x y : X) = (y : S) :=
  rfl

theorem coe_connectedComponentSubtypeHomeomorph_symm {S : Set X} (x : S)
    (c : connectedComponentIn S (x : X)) :
    (((connectedComponentSubtypeHomeomorph x).symm c : connectedComponent x) : S) =
      ⟨c, connectedComponentIn_subset S x c.2⟩ := by
  refine Subtype.ext ?_
  conv_rhs => rw [← (connectedComponentSubtypeHomeomorph x).apply_symm_apply c]
  rfl

/-- The boundary points of a component of a surface are the boundary points of the surface that
lie on it. -/
theorem mem_boundary_connectedComponentIn_iff {S : Set X} [ChartedSpace (EuclideanHalfSpace 2) S]
    (x : S) (c : connectedComponentIn S (x : X)) :
    c ∈ TopManifold.boundary 2 (connectedComponentIn S (x : X)) ↔
      (⟨c, connectedComponentIn_subset S x c.2⟩ : S) ∈ TopManifold.boundary 2 S := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have ho : IsOpenEmbedding fun d : connectedComponentIn S (x : X) =>
      (((connectedComponentSubtypeHomeomorph x).symm d : connectedComponent x) : S) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp
      (connectedComponentSubtypeHomeomorph x).symm.isOpenEmbedding
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding ho c,
    coe_connectedComponentSubtypeHomeomorph_symm]

end Manifold3

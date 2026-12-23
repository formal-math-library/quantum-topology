import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundingClass
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformToSubspace

/-!
# The boundary of a 3-manifold with the group of a boundary surface

Let a connected 3-manifold, compact or not, have trivial second homotopy and let a part of its
boundary have the same fundamental group. If a component of the boundary that is not in that part
is compact, then so is the manifold, and its boundary is that part and that component.

## Main results

* `Canon.compactSpace_and_manifoldBoundary_eq_union`
-/

noncomputable section

open Set
open scoped Topology Topology.Homotopy

namespace Canon

/-- A connected 3-manifold without second homotopy that has the group of a part of its boundary
and a compact boundary component not in that part is compact, with no further boundary. -/
theorem compactSpace_and_manifoldBoundary_eq_union {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hπ : ∀ x : X, Subsingleton (π_ 2 X x)) {A : Set X} (hA : A ⊆ manifoldBoundary 3 X) {a : A}
    (hπ₁ : Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {y : X} (hy : y ∈ manifoldBoundary 3 X)
    (hC : IsCompact (connectedComponentIn (manifoldBoundary 3 X) y))
    (hyA : y ∉ A) :
    CompactSpace X ∧ manifoldBoundary 3 X = A ∪ connectedComponentIn (manifoldBoundary 3 X) y := by
  have := hX.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact compactSpace_and_manifoldBoundary_eq_union_of_homologous hX hA hy hC hyA
    fun z hz ↦ exists_sub_boundary_mem_twistedWithin_of_piTwo hπ hπ₁
      (isPathConnected_singleton (a : X)) rfl (singleton_subset_iff.2 a.2) (hz ▸ zero_mem _)

end Canon

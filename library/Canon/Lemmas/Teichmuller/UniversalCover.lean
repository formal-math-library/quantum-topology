/-
The universal covering space of a connected surface with an ideal triangulation.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Surface.IdealRealization.Atlas

/-!
# The universal covering space of a triangulated surface

A surface with an ideal triangulation is glued from ideal triangles, and the glued space has
charts in the half-plane.  So the surface is locally path-connected and semilocally simply
connected, and when it is connected it has a universal covering space: a simply connected space
with a covering map onto the surface.  Two universal covering spaces are homeomorphic over the
surface.

## Main statements

* `Surface.IdealTriangulation.locallyPathConnectedSpace`: a triangulated surface is locally
  path-connected.
* `Surface.IdealTriangulation.exists_universalCover`: a connected triangulated surface has a
  universal covering space.
* `Surface.IdealTriangulation.exists_homeomorph_of_simplyConnected`: it is unique.
-/

open Topology
open scoped Manifold

universe u

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F : Type u} {E : Type*}

/-- A surface with an ideal triangulation is locally path-connected. -/
theorem locallyPathConnectedSpace (T : IdealTriangulation S F E) : LocallyPathConnectedSpace S := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  have : LocallyPathConnectedSpace (IdealRealization T.side) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (IdealRealization T.side)
  exact T.toHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace

/-- A covering space of a surface with an ideal triangulation is locally path-connected. -/
theorem locallyPathConnectedSpace_of_isCoveringMap (T : IdealTriangulation S F E) {X : Type*}
    [TopologicalSpace X] {π : X → S} (hπ : IsCoveringMap π) : LocallyPathConnectedSpace X :=
  have := T.locallyPathConnectedSpace
  hπ.locallyPathConnectedSpace

/-- **The universal covering space.**  A connected surface with an ideal triangulation has a
universal covering space: a simply connected space, which is locally path-connected, with a
covering map onto the surface. -/
theorem exists_universalCover [ConnectedSpace S] (T : IdealTriangulation S F E) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S),
      SimplyConnectedSpace X ∧ LocallyPathConnectedSpace X ∧ IsCoveringMap π ∧
        Function.Surjective π := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  have hloc : LocallyPathConnectedSpace (IdealRealization T.side) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (IdealRealization T.side)
  have hconn : ConnectedSpace (IdealRealization T.side) :=
    T.toHomeomorph.symm.surjective.connectedSpace T.toHomeomorph.symm.continuous
  have hpath : PathConnectedSpace (IdealRealization T.side) :=
    pathConnectedSpace_iff_connectedSpace.2 hconn
  obtain ⟨X, tX, p, hp, hsurj, hX⟩ :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2)
      (IdealRealization T.side)).exists_isCoveringMap_simplyConnectedSpace
  exact ⟨X, tX, T.toHomeomorph ∘ p, hX, hp.locallyPathConnectedSpace,
    hp.homeomorph_comp T.toHomeomorph, T.toHomeomorph.surjective.comp hsurj⟩

/-- **The universal covering space is unique.**  Two simply connected covering spaces of a
surface with an ideal triangulation are homeomorphic over the surface, by a homeomorphism that
carries a given point of the first to a given point of the second over the same point of the
surface. -/
theorem exists_homeomorph_of_simplyConnected (T : IdealTriangulation S F E) {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [SimplyConnectedSpace X] [SimplyConnectedSpace X']
    {π : X → S} {π' : X' → S} (hπ : IsCoveringMap π) (hπ' : IsCoveringMap π') (a : X) (a' : X')
    (h : π a = π' a') : ∃ φ : X ≃ₜ X', π' ∘ φ = π ∧ φ a = a' :=
  have := T.locallyPathConnectedSpace_of_isCoveringMap hπ
  have := T.locallyPathConnectedSpace_of_isCoveringMap hπ'
  hπ.exists_homeomorph_of_simplyConnected hπ' a a' h

end IdealTriangulation

end Surface

import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.Analysis.Complex.Basic

/-!
# Simply connected compact surfaces

A compact surface of type `(0, b)` with trivial fundamental group is the sphere for `b = 0` and
the closed disc for `b > 0`: capped, it is a closed surface all whose maps to the circle and to the
projective plane lift, hence a sphere.

## Main results

* `Canon.nonempty_homeomorph_closedBall_of_simplyConnected`: the disc;
* `Canon.IsSurfaceOfType.nonempty_homeomorph_sphere`: type `(g, 0)` with trivial group;
* `Canon.IsSurfaceOfType.nonempty_homeomorph_closedBall`: type `(g, b)`, `b > 0`, trivial group.
-/

noncomputable section

open Set Metric Function

namespace Canon

variable {S : Type*} [TopologicalSpace S]

/-- A compact simply connected surface with boundary is a closed disc. -/
theorem nonempty_homeomorph_closedBall_of_simplyConnected [CompactSpace S] [SimplyConnectedSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (hb : (manifoldBoundary 2 S).Nonempty) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨κ, hκ, ⟨B⟩⟩ := h.nonempty_circleBoundary
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have : ConnectedSpace B.cappedSet := B.connectedSpace_cappedSet
  have : T2Space B.cappedSet := inferInstance
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_hasLiftableMaps (B.manifoldInterior_cappedSet h)
    (B.hasLiftableMaps_cappedSet h)
  obtain ⟨ψ⟩ := B.nonempty_homeomorph_closedBall h hb φ
  exact ⟨ψ.trans ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by
    simp).symm : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1)⟩

variable {g b : ℕ}

/-- A surface of some type with trivial fundamental group is simply connected. -/
theorem IsSurfaceOfType.simplyConnectedSpace (h : IsSurfaceOfType g b S) {x : S}
    (hπ : Subsingleton (FundamentalGroup S x)) : SimplyConnectedSpace S := by
  have := h.connectedSpace
  choose e he using h.orientable.1.exists_chart
  let : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun y ↦ mem_range_self y }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have hp : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ ↦ ?_⟩
  have : Subsingleton (FundamentalGroup S y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (hp.somePath x y)).toEquiv.symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- A surface without boundary circles and with trivial fundamental group is a sphere. -/
theorem IsSurfaceOfType.nonempty_homeomorph_sphere (h : IsSurfaceOfType g 0 S) {x : S}
    (hπ : Subsingleton (FundamentalGroup S x)) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := h.compactSpace
  have := h.orientable.1.t2Space
  have := h.simplyConnectedSpace hπ
  obtain ⟨e⟩ := h.boundaryComponents
  have hint : manifoldInterior 2 S = univ := eq_univ_of_forall fun y ↦ by
    by_contra hy
    exact (e (ConnectedComponents.mk ⟨y, hy⟩)).elim0
  exact nonempty_homeomorph_sphere_of_simplyConnected hint

/-- A surface with boundary circles and with trivial fundamental group is a closed disc. -/
theorem IsSurfaceOfType.nonempty_homeomorph_closedBall (h : IsSurfaceOfType g b S) (hb : 0 < b)
    {x : S} (hπ : Subsingleton (FundamentalGroup S x)) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  have := h.compactSpace
  have := h.simplyConnectedSpace hπ
  obtain ⟨e⟩ := h.boundaryComponents
  obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, hb⟩)
  exact nonempty_homeomorph_closedBall_of_simplyConnected h.orientable.1 ⟨y.1, y.2⟩

end Canon

end

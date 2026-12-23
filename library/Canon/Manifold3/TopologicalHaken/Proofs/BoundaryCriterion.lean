/-
Haken manifolds with boundary are read off the boundary surfaces.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.TopologicalHaken.Proofs.Ball
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCase
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary

/-!
# The boundary decides whether a manifold with boundary is Haken

An irreducible manifold with a sphere in its boundary is the ball, and the ball is not Haken, so
a compact orientable irreducible 3-manifold with boundary is Haken exactly when some component of
its boundary is no sphere.

## Main results

* `NormalSurfaces.Haken.nonempty_homeomorph_closedBall_of_boundary_sphere`
* `NormalSurfaces.Haken.isPi1Haken_iff_exists_component_not_sphere`
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

open Manifold3

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]

/-- A compact orientable irreducible 3-manifold with a sphere among the components of its boundary
is the ball. -/
theorem nonempty_homeomorph_closedBall_of_boundary_sphere
    (hM : TopManifold.IsTopologicalManifold 3 M) (hor : Canon.IsOrientableManifold 3 M)
    (hirr : IsIrreducible M) {x : M} (hx : x ∈ TopManifold.boundary 3 M)
    (φ : connectedComponentIn (TopManifold.boundary 3 M) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hM.t2Space
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := (hirr.toOther hM).exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  by_contra hball
  rw [hM.boundary_eq_other] at hx φ
  have himg : e '' connectedComponentIn (Canon.manifoldBoundary 3 M) x =
      connectedComponentIn (Canon.manifoldBoundary 3 X) (e x) := by
    rw [← Canon.image_manifoldBoundary e, e.image_connectedComponentIn hx]
  exact ((hirr.toOther hM).of_homeomorph e).isEmpty_boundaryComponent_homeomorph_sphere
    ⟨fun f => hball ⟨e.trans f⟩⟩ (e x) ((Canon.image_manifoldBoundary e).subset ⟨x, hx, rfl⟩)
    |>.false (((Homeomorph.setCongr himg.symm).trans (e.image _).symm).trans φ)

/-- A compact orientable irreducible 3-manifold with boundary is Haken exactly when some
component of its boundary is no sphere. -/
theorem isPi1Haken_iff_exists_component_not_sphere (hM : TopManifold.IsTopologicalManifold 3 M)
    (ho : Nonempty (TopManifold.Orientation 3 M)) (hirr : IsIrreducible M)
    (hb : (TopManifold.boundary 3 M).Nonempty) :
    IsPi1Haken M ↔ ∃ x ∈ TopManifold.boundary 3 M,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 M) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hs
    obtain ⟨x, hx⟩ := hb
    obtain ⟨φ⟩ := hs x hx
    obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_boundary_sphere hM
      (isOrientableManifold_of_orientation hM ho.some) hirr hx φ
    exact not_isPi1Haken_of_homeomorph_closedBall e h
  · rintro ⟨x, hx, hsph⟩
    refine isPi1Haken_of_boundary_or_cohomology hM ho hirr (fun ⟨e⟩ => hsph.false ?_) (.inl hb)
    have hbd : TopManifold.boundary 3 M = e ⁻¹' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
      rw [← TopManifold.boundary_closedBall, TopManifold.preimage_boundary]
    let g : {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1}
        ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      { toFun := fun y => ⟨y.1.1, mem_sphere_zero_iff_norm.2 y.2⟩
        invFun := fun y => ⟨⟨y.1, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let f : TopManifold.boundary 3 M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ((Homeomorph.setCongr hbd).trans (e.subtype fun _ => Iff.rfl)).trans g
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1
        (isPreconnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) _ _)
    have := f.symm.surjective.denseRange.preconnectedSpace f.symm.continuous
    exact (Homeomorph.setCongr
      ((isPreconnected_iff_preconnectedSpace.2 this).connectedComponentIn hx)).trans f

end NormalSurfaces.Haken

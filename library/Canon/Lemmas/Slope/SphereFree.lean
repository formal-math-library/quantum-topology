/-
Connected surfaces with boundary are no 2-spheres.
-/
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.Slope.BoundarySlope

/-!
# Connected surfaces with boundary are no 2-spheres

The essential surfaces of a given slope have no component that is a 2-sphere.  A connected surface
with boundary has no such component, because a 2-sphere has no boundary.

## Main results

* `TopManifold.IsProperSubmanifold.isEmpty_homeomorph_sphere`: a connected surface that meets the
  boundary of a 3-manifold.
* `Knot.Tube.HasBoundarySlope.isEmpty_homeomorph_sphere`: a connected surface of the exterior of a
  knot that has a boundary slope.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

/-- A connected surface that is properly embedded in a 3-manifold and meets its boundary has no
component that is a 2-sphere. -/
theorem TopManifold.IsProperSubmanifold.isEmpty_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsProperSubmanifold 3 2 S) [ConnectedSpace ↥S]
    (hb : (S ∩ boundary 3 X).Nonempty) (y : ↥S) :
    IsEmpty (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨x, hx, hxb⟩ := hb
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e : ↥S ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((Homeomorph.Set.univ ↥S).symm.trans (Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ y).symm)).trans g
  have h := (mem_boundary_iff_of_isLocalHomeomorph e.isLocalHomeomorph ⟨x, hx⟩).2
    ((hS.mem_boundary_subtype_iff ⟨x, hx⟩).2 hxb)
  rw [boundary_eq_empty_of_chartedSpace] at h
  exact h

/-- A connected surface of the exterior of a knot that has a boundary slope has no component that
is a 2-sphere. -/
theorem Knot.Tube.HasBoundarySlope.isEmpty_homeomorph_sphere {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {o : Manifold.Orientation (𝓡 3) M}
    {S : Set ↥T.exterior} {p q : ℤ} (h : T.HasBoundarySlope o S p q) [ConnectedSpace ↥S] (y : ↥S) :
    IsEmpty (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  h.isProperSubmanifold.isEmpty_homeomorph_sphere
    (T.boundary_exterior_knot.symm ▸ h.nonempty_inter) y

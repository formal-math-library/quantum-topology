/-
The spaces that carry smooth manifolds, with and without corners.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.FactorizationHomology.SurfaceExcision
import Canon.Geometry.Manifold.Corners.SmoothStructure
import Canon.Lemmas.TopManifold.Closed

/-!
# Spaces that carry smooth manifolds

The space of a closed smooth manifold is a closed topological manifold, and the space of a smooth
manifold with corners is a topological manifold with corners.

## Main results

* `SharedLemmasB.isClosedManifold_carrier`
* `SharedLemmasB.isManifoldWithCorners_carrier`
-/

open scoped Manifold NNReal

namespace SharedLemmasB

/-- The space of a closed smooth manifold is a closed topological manifold. -/
theorem isClosedManifold_carrier {m : ℕ} (M : Unoriented.BordismB.ClosedManifold m) :
    TopManifold.IsClosedManifold m M.carrier :=
  TopManifold.IsClosedManifold.of_chartedSpace

/-- The quadrant is a product of half-lines. -/
def quadrantHomeomorph (k : ℕ) : EuclideanQuadrant k ≃ₜ (Fin k → ℝ≥0) × (Fin 0 → ℝ) where
  toFun x := (fun i => ⟨x.1 i, x.2 i⟩, Fin.elim0)
  invFun p := ⟨WithLp.toLp 2 fun i => p.1 i, fun i => (p.1 i).2⟩
  right_inv p := Prod.ext rfl (Subsingleton.elim _ _)

/-- The space of a smooth manifold with corners is a topological manifold with corners. -/
theorem isManifoldWithCorners_carrier {k : ℕ} (X : SmoothManifoldWithCorners k) :
    FactorizationHomology.IsManifoldWithCorners k X.carrier := by
  obtain ⟨A, -⟩ := Quot.exists_rep X.smoothStructure
  let : ChartedSpace (EuclideanQuadrant k) X.carrier :=
    { atlas := A.charts
      chartAt := fun x => (A.covers x).choose
      mem_chart_source := fun x => (A.covers x).choose_spec.2
      chart_mem_atlas := fun x => (A.covers x).choose_spec.1 }
  have := (modelWithCornersEuclideanQuadrant k).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanQuadrant k) X.carrier
  exact ⟨inferInstance, inferInstance, fun x =>
    ⟨k, 0, (chartAt (EuclideanQuadrant k) x).transHomeomorph (quadrantHomeomorph k), rfl,
      mem_chart_source (EuclideanQuadrant k) x⟩⟩

end SharedLemmasB

/-
Smooth structures of closed topological surfaces, from the charts of `TopManifold`.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Port.Manifold.Surface.Smoothable

/-!
# Closed topological surfaces are smoothable

The charts of a closed manifold of dimension two are charts to the plane, so the smooth atlas of
a compact Hausdorff space with plane charts applies.

## Main results

* `Surface.exists_chartedSpace_isManifold_of_isClosedManifold`
-/

open scoped Manifold ContDiff

namespace Surface

/-- A closed topological surface has a smooth atlas. -/
theorem exists_chartedSpace_isManifold_of_isClosedManifold {X : Type*} [TopologicalSpace X]
    (h : TopManifold.IsClosedManifold 2 X) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs := by
  have := h.compactSpace
  have := h.t2Space
  exact Port.exists_chartedSpace_isManifold_of_surface
    (Set.eq_univ_of_forall fun x => h.exists_chart x)

end Surface

/-
Closed surfaces of positive genus with marked points.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeGenus
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Closed surfaces of positive genus with marked points

A closed surface of positive genus with a nonempty set of marked points is a bordered surface with
marked points: it has no boundary and is no sphere.

* `MarkedSurface.isBordered_of_isOfType`: the statement.
-/

open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- A closed surface of positive genus with some marked point is a bordered surface with marked
points. -/
theorem isBordered_of_isOfType (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hg : 1 ≤ g)
    (hS : Surface.IsOfType S g 0 0) {M : Finset S} (hM : M.Nonempty) : IsBordered o M := by
  have := hS.boundarylessManifold (𝓡∂ 2)
  have hb : (𝓡∂ 2).boundary S = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  refine ⟨hM, by simp [hb], fun ⟨e⟩ => ?_, by simp [hb], by simp [hb], by simp [hb]⟩
  have h0 : Surface.IsOfType S 0 0 0 := by
    refine ⟨Fin.elim0, ∅, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, rfl, ⟨?_⟩⟩
    refine (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).trans ?_
    exact (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))
  exact absurd (hS.genus_unique h0) (by omega)

end MarkedSurface

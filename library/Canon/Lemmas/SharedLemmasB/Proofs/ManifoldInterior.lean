import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Geometry.Manifold.Topological
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Interior points of a manifold

An interior point of a manifold has an open neighbourhood homeomorphic to the whole of `ℝⁿ`
(`Topology.manifoldInterior`) or, in the other wording, an open neighbourhood homeomorphic to an
open subset of `ℝⁿ` (`Canon.manifoldInterior`). Both are the points outside the boundary.
-/

namespace SharedLemmasB

open TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- The two notions of an interior point agree on manifolds with boundary. -/
theorem manifoldInterior_eq_other (h : IsTopologicalManifold n X) :
    Topology.manifoldInterior n X = Canon.manifoldInterior n X := by
  rw [← h.compl_boundary_eq_other]
  ext x
  exact exists_isOpen_homeomorph_euclideanSpace_iff.trans
    ⟨fun ⟨Ψ, hΨ⟩ => notMem_boundary_of_mem_source Ψ hΨ, (h.exists_chart x).resolve_right⟩

end SharedLemmasB

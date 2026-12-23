/-
The components of a set made of finitely many tori.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected

/-!
# Components of finitely many tori

* `Manifold3.Additivity.nonempty_homeomorph_component_tori`: a component of a set homeomorphic
  to finitely many copies of the torus is a torus.
-/

open Set Topology

namespace Manifold3.Additivity

/-- A component of a set made of finitely many copies of the torus is a torus. -/
theorem nonempty_homeomorph_component_tori {X : Type*} [TopologicalSpace X] {T : Set X} {k : ℕ}
    (e : T ≃ₜ Fin k × (Circle × Circle)) {y : X} (hy : y ∈ T) :
    Nonempty (↥(connectedComponentIn T y) ≃ₜ Circle × Circle) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have himg : e '' connectedComponent ⟨y, hy⟩ = {(e ⟨y, hy⟩).1} ×ˢ (univ : Set (Circle × Circle)) := by
    rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ _), image_univ,
      e.surjective.range_eq, connectedComponentIn_univ, connectedComponent_prod,
      connectedComponent_eq_singleton, PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨(((Homeomorph.setCongr (connectedComponentIn_eq_image hy)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans ((e.image _).trans
    ((Homeomorph.setCongr himg).trans ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ _))))))⟩

end Manifold3.Additivity

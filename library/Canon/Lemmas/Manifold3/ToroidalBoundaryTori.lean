/-
The components of a toroidal boundary are tori.
-/
import Canon.Lemmas.Manifold3.ToriComponents
import Canon.Manifold3.ToroidalBoundary

/-!
# Components of a toroidal boundary

The converse of `Manifold3.hasToroidalBoundary_of_forall_component`.

## Main results

* `Manifold3.HasToroidalBoundary.nonempty_homeomorph_torus`: each component of a boundary made of
  finitely many tori is a torus.
-/

namespace Manifold3

/-- Each component of a boundary made of finitely many tori is a torus. -/
theorem HasToroidalBoundary.nonempty_homeomorph_torus {M : Type*} [TopologicalSpace M]
    (h : HasToroidalBoundary M) {y : M} (hy : y ∈ TopManifold.boundary 3 M) :
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle) := by
  obtain ⟨k, ⟨e⟩⟩ := h
  exact Additivity.nonempty_homeomorph_component_tori e hy

end Manifold3

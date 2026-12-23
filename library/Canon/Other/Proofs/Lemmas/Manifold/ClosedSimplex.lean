import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Topology.Algebra.Monoid

/-!
# Closed simplices
-/

open Set

namespace Canon

/-- Closed simplices grow with their vertex sets. -/
theorem closedSimplex_mono {V : Type*} [Fintype V] {s t : Finset V} (h : s ⊆ t) :
    closedSimplex s ⊆ closedSimplex t := fun _ hx ↦ ⟨hx.1, fun v hv ↦ hx.2 v fun hv' ↦ hv (h hv')⟩

/-- Closed simplices are closed. -/
theorem isClosed_closedSimplex {V : Type*} [Fintype V] (s : Finset V) :
    IsClosed (closedSimplex s) := by
  have heq : closedSimplex s = stdSimplex ℝ V ∩ ⋂ v ∈ (s : Set V)ᶜ, {x | x v = 0} := by
    ext x
    simp [closedSimplex]
  rw [heq]
  exact (isClosed_stdSimplex ℝ V).inter
    (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)

end Canon

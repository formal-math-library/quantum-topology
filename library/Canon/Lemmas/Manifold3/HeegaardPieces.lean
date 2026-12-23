/-
The pieces of a Heegaard splitting as compact three-manifolds with boundary.
-/
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.Basic

/-!
# The pieces of a Heegaard splitting

Each piece of a Heegaard splitting of a Hausdorff space is, with its subspace topology, a
three-manifold, and its boundary is the surface in which it meets the other piece.

## Main results

* `Manifold3.IsHeegaardSplitting.isTopologicalManifold_fst`,
  `Manifold3.IsHeegaardSplitting.image_boundary_fst`, and the same for the second piece.
-/

open Set TopManifold

namespace Manifold3.IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The first piece of a Heegaard splitting is a three-manifold. -/
theorem isTopologicalManifold_fst (h : IsHeegaardSplitting g H₁ H₂) :
    IsTopologicalManifold 3 H₁ := by
  have := h.secondCountableTopology
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  exact isTopologicalManifold_of_forall_exists_chart
    (exists_halfSpaceChart_of_homeomorph_handlebody e)

/-- The second piece of a Heegaard splitting is a three-manifold. -/
theorem isTopologicalManifold_snd (h : IsHeegaardSplitting g H₁ H₂) :
    IsTopologicalManifold 3 H₂ :=
  h.symm.isTopologicalManifold_fst

/-- The boundary of the first piece of a Heegaard splitting is the surface. -/
theorem image_boundary_fst (h : IsHeegaardSplitting g H₁ H₂) :
    Subtype.val '' TopManifold.boundary 3 H₁ = H₁ ∩ H₂ := by
  rw [h.boundary_fst]
  exact Subtype.image_preimage_coe H₁ H₂

/-- The boundary of the second piece of a Heegaard splitting is the surface. -/
theorem image_boundary_snd (h : IsHeegaardSplitting g H₁ H₂) :
    Subtype.val '' TopManifold.boundary 3 H₂ = H₁ ∩ H₂ := by
  rw [h.symm.image_boundary_fst, inter_comm]

end Manifold3.IsHeegaardSplitting

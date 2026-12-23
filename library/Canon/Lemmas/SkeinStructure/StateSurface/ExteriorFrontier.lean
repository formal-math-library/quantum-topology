/-
The boundary of an adapted exterior in the 3-sphere.
-/
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold

/-!
# The boundary of an adapted exterior

The boundary as a manifold of an exterior adapted to a surface is the part of it that is not
interior in the 3-sphere.

## Main results

* `SkeinStructure.mem_boundary_exterior_iff`
-/

open scoped Manifold
open Metric Set Topology

namespace SkeinStructure

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A point of an adapted exterior is on the boundary when it is not interior in the sphere. -/
theorem mem_boundary_exterior_iff (h : L.IsExteriorAdaptedTo F E) (x : E) :
    x ∈ TopManifold.boundary 3 E ↔ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ interior E := by
  obtain ⟨ν, hν, -, hdisj, -, hE⟩ := h
  constructor
  · intro hb hx
    have hf : IsOpenEmbedding (inclusion (interior_subset (s := E))) :=
      IsOpenEmbedding.inclusion _ (isOpen_interior.preimage continuous_subtype_val)
    have h' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf ⟨x, hx⟩).1 hb
    rw [TopManifold.boundary_subtype_of_isOpen isOpen_interior,
      TopManifold.boundary_eq_empty_of_chartedSpace] at h'
    exact h'
  · intro hx
    rw [Tubes.boundary_exterior hν hdisj hE]
    refine (Tubes.exists_eq_or_mem_compl hν hdisj hE x.2).resolve_right fun h' => hx ?_
    exact interior_maximal (Tubes.compl_closedBundle_subset hE)
      (Tubes.isClosed_iUnion_image_closedBall hν).isOpen_compl h'

end SkeinStructure

import Canon.Lemmas.Port.Manifold.TopologicalManifold

/-!
# The boundary of a disjoint union
-/

open Set Topology

namespace Port

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding preserves and reflects boundary points. -/
theorem mem_manifoldBoundary_iff_of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    f x ∈ manifoldBoundary n Y ↔ x ∈ manifoldBoundary n X := by
  have : Nonempty X := ⟨x⟩
  exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (hf.toOpenPartialHomeomorph f) (mem_univ x)).symm

end Port

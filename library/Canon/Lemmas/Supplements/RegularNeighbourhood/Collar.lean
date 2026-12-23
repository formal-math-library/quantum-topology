/-
Collars around a compact set.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Collars around a compact set

A neighbourhood of a compact set `X` is often a product away from `X`: its points off `X` are pairs
of a point of a surface and a height, and they tend to `X` as the height tends to `-∞`.

## Main definition and results

* `Supplements.RegularNeighbourhood.IsCollarAround X G`: the map `G` is such a product.
* `Supplements.RegularNeighbourhood.IsCollarAround.compactSpace`: its base is compact.
-/

open Set Topology Function

namespace Supplements.RegularNeighbourhood

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]

/-- The map `G` of `S × ℝ` is a collar around the set `X` of the space `M`: an open embedding off
`X` whose points tend to `X` as the height tends to `-∞`.  So the points of `X` and those of height
at most `b` form a compact neighbourhood of `X`, for each `b`. -/
structure IsCollarAround (X : Set M) (G : S × ℝ → M) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding G
  /-- It misses the set. -/
  notMem : ∀ z, G z ∉ X
  /-- The set and the points up to a height form a compact set. -/
  isCompact : ∀ b : ℝ, IsCompact (X ∪ G '' {z | z.2 ≤ b})
  /-- The set and the points below a height form an open set. -/
  isOpen : ∀ b : ℝ, IsOpen (X ∪ G '' {z | z.2 < b})

namespace IsCollarAround

variable {X : Set M} {G : S × ℝ → M} (h : IsCollarAround X G)

include h

/-- A point of the collar lies in the part over a set of places exactly if its place does. -/
theorem apply_mem_iff {A : Set (S × ℝ)} (z : S × ℝ) : G z ∈ X ∪ G '' A ↔ z ∈ A := by
  simp [h.notMem z, h.isOpenEmbedding.injective.mem_set_image]

/-- The base of a collar is compact. -/
theorem compactSpace : CompactSpace S := by
  have h1 : G '' {z | z.2 = 0} = (X ∪ G '' {z | z.2 ≤ 0}) \ (X ∪ G '' {z | z.2 < 0}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(h.apply_mem_iff z).2 (le_of_eq hz), fun h' => ((h.apply_mem_iff z).1 h').ne hz⟩
    · rintro ⟨hx | ⟨z, hz, rfl⟩, hx'⟩
      · exact absurd (Or.inl hx) hx'
      · exact ⟨z, le_antisymm hz (not_lt.1 fun h' => hx' ((h.apply_mem_iff z).2 h')), rfl⟩
  have h2 : IsCompact (G '' {z | z.2 = 0}) := h1 ▸ (h.isCompact 0).diff (h.isOpen 0)
  have h3 := (h.isOpenEmbedding.isInducing.isCompact_iff.2 h2).image continuous_fst
  exact ⟨h3.of_isClosed_subset isClosed_univ fun s _ => ⟨(s, 0), rfl, rfl⟩⟩

end IsCollarAround

end Supplements.RegularNeighbourhood

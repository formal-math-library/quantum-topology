import Canon.Other.Proofs.Manifold.DehnFilling
import Mathlib.Topology.Separation.Hausdorff

/-!
# The topology of a Dehn filling

A Dehn filling of finitely many tori of a Hausdorff space is Hausdorff, and that of a compact
space is compact.

## Main results

* `Canon.IsDehnFillingBy.t2Space_of_t2Space`
* `Canon.IsDehnFillingBy.compactSpace_of_compactSpace`
-/

noncomputable section

open Set Topology

namespace Canon

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}

/-- A filling of a Hausdorff space along finitely many tori is Hausdorff: its diagonal is the
union of the images of the diagonals of the closed pieces. -/
theorem IsDehnFillingBy.t2Space_of_t2Space [T2Space M] (hf : IsDehnFillingBy e s j h) :
    T2Space N := by
  refine t2_iff_isClosed_diagonal.2 ?_
  have hd : diagonal N =
      Prod.map j j '' diagonal M ∪ ⋃ i, Prod.map (h i) (h i) '' diagonal SolidTorus := by
    refine Subset.antisymm ?_ (union_subset ?_ (iUnion_subset fun i => ?_))
    · rintro ⟨x, y⟩ (rfl : x = y)
      rcases (hf.union_eq_univ ▸ mem_univ x : x ∈ range j ∪ ⋃ i, range (h i)) with ⟨a, rfl⟩ | hx
      · exact .inl ⟨(a, a), rfl, rfl⟩
      · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hx
        exact .inr (mem_iUnion.2 ⟨i, (a, a), rfl, rfl⟩)
    all_goals rintro _ ⟨⟨a, b⟩, (rfl : a = b), rfl⟩; rfl
  rw [hd]
  exact ((hf.isClosedEmbedding.prodMap hf.isClosedEmbedding).isClosedMap _
    isClosed_diagonal).union (isClosed_iUnion_of_finite fun i =>
      ((hf.isClosedEmbedding_solidTorus i).prodMap
        (hf.isClosedEmbedding_solidTorus i)).isClosedMap _ isClosed_diagonal)

/-- A filling of a compact space is compact. -/
theorem IsDehnFillingBy.compactSpace_of_compactSpace [CompactSpace M]
    (hf : IsDehnFillingBy e s j h) : CompactSpace N :=
  ⟨hf.union_eq_univ ▸ (isCompact_range hf.isClosedEmbedding.continuous).union
    (isCompact_iUnion fun i => isCompact_range (hf.isClosedEmbedding_solidTorus i).continuous)⟩

end Canon

end

/-
CW complexes are compactly generated.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# CW complexes are compactly generated

The topology of a Hausdorff CW complex is coherent with its closed cells, which are compact.

## Main results

* `Topology.CWComplex.compactlyGeneratedSpace`: **CW complexes are compactly generated.**
-/

open Set

namespace Topology.CWComplex

/-- A Hausdorff CW complex is compactly generated. -/
instance compactlyGeneratedSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : CompactlyGeneratedSpace X := by
  have : CompactlyCoherentSpace X := by
    refine CompactlyCoherentSpace.of_isClosed fun A hA ↦ ?_
    rw [CWComplex.closed (univ : Set X) A (subset_univ A)]
    intro n j
    have hK : IsCompact (RelCWComplex.closedCell (C := (univ : Set X)) n j) :=
      RelCWComplex.isCompact_closedCell
    have h := hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (hA _ hK)
    rwa [Subtype.image_preimage_coe, inter_comm] at h
  infer_instance

end Topology.CWComplex

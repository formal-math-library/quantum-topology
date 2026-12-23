/-
The pieces of a set where a field does not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# Pieces of a still set

A set where a field does not move is covered by its core and by regions near the zeros of the field.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.piece`: the core and the regions near the zeros.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_cutoff`: cut-off functions for the pieces.
-/

open Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} (N : StillSet he u J)

namespace StillSet

/-- The core and the regions near the zeros. -/
def piece : Option J → Set Y
  | none => N.core
  | some j => (N.chart j).toFun '' closure (N.chart j).region

variable {N}

theorem piece_subset_domain (i : Option J) : N.piece i ⊆ N.domain := by
  rcases i with _ | j
  · exact subset_union_left
  · exact (subset_iUnion (fun j => (N.chart j).toFun '' closure (N.chart j).region) j).trans
      subset_union_right

theorem carrier_subset_domain : N.carrier ⊆ N.domain :=
  N.carrier_subset.trans (union_subset_union interior_subset
    (iUnion_mono fun _ => image_mono subset_closure))

variable [T2Space Y] [CompactSpace Y] [Finite J]

/-- **Cut-off functions for the pieces.** -/
theorem exists_cutoff : ∃ χ : Option J → Y → ℝ, (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
    (∀ i y, χ i y ∈ Icc 0 1) ∧ (∀ i, ∀ y ∉ N.piece i, ∀ᶠ z in 𝓝 y, χ i z = 0) ∧
      ∀ y ∈ N.carrier, ∃ i, ∀ᶠ z in 𝓝 y, χ i z = 1 := by
  let O : Option J → Set Y
    | none => interior N.core
    | some j => (N.chart j).toFun '' (N.chart j).region
  have hO (i : Option J) : IsOpen (O i) := by
    rcases i with _ | j
    · exact isOpen_interior
    · exact (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
        (subset_closure.trans (N.chart j).closure_subset)
  have hOp (i : Option J) : O i ⊆ N.piece i := by
    rcases i with _ | j
    exacts [interior_subset, image_mono subset_closure]
  obtain ⟨v, hv, hv1, hv2⟩ := exists_subset_iUnion_closure_subset N.isClosed_carrier hO
    (fun _ _ => toFinite _) (N.carrier_subset.trans (union_subset
      (subset_iUnion_of_subset none .rfl) (iUnion_subset fun j =>
        subset_iUnion_of_subset (some j) .rfl)))
  choose χ h0 h1 h01 using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hO i).isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 (hv2 i))
  refine ⟨fun i => χ i, fun i => (χ i).contMDiff, fun i => h01 i, fun i y hy => ?_, fun y hy => ?_⟩
  · exact eventually_nhdsSet_iff_forall.1 (h0 i) y fun h => hy (hOp i h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hv hy)
    exact ⟨i, eventually_nhdsSet_iff_forall.1 (h1 i) y (subset_closure hi)⟩

end StillSet

end SeibergWitten.VortexEnd

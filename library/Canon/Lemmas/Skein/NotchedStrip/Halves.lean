/-
The two halves of the strip without points of its right edge glue along its middle line.
-/
import Canon.Lemmas.Skein.NotchedStrip.HalvesCut
import Canon.Lemmas.Skein.StripGluing

/-!
# The two halves of the strip without points of its right edge glue along its middle line

The surface `Skein.NotchedStrip.surface N` is the strip `[0, 1] × ℝ` without the points `(1, y)`,
`y ∈ N`, of its right edge.  Its left half is a copy of the strip
(`Skein.NotchedStrip.halfLeft`) and its right half is a copy of the surface itself
(`Skein.NotchedStrip.halfRight`).  This file proves that the two maps glue the strip and the
surface to the surface along a boundary component of each: both are closed embeddings, their
images cover the surface, and the images meet in the middle line, which is the image of the
right line of the strip and the image of the left edge of the surface.

## Main definitions

* `Skein.NotchedStrip.leftEdge N`: the left edge `{0} × ℝ` of the surface.

## Main statements

* `Skein.NotchedStrip.connectedComponentIn_boundary_eq_leftEdge`: the left edge is a connected
  component of the boundary of the surface.
* `Skein.NotchedStrip.range_halfLeft_inter_range_halfRight`: the two halves meet in the middle
  line.
* `Skein.NotchedStrip.isBoundaryGluing_half`: the two halves glue the strip and the surface to
  the surface.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

variable (N) in
/-- The left edge `{0} × ℝ` of the surface. -/
def leftEdge : Set (surface N) := {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0}

/-- The left edge lies in the boundary of the surface. -/
theorem leftEdge_subset_boundary : leftEdge N ⊆ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) :=
  fun z hz => (mem_boundary_iff z).2 (Or.inl hz)

/-- The connected component of the boundary of the surface through a point of the left edge is
the left edge. -/
theorem connectedComponentIn_boundary_eq_leftEdge {x : surface N} (hx : x ∈ leftEdge N) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) x = leftEdge N := by
  have hxb := leftEdge_subset_boundary hx
  have hx0 : ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := hx
  ext z
  constructor
  · intro hz
    have hzb := connectedComponentIn_subset _ _ hz
    have h := (connectedComponentIn_eq_iff hxb hzb).1 (connectedComponentIn_eq hz)
    exact h.1.symm.trans hx0
  · intro hz
    have hz0 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := hz
    have hzb := leftEdge_subset_boundary hz
    have h := (connectedComponentIn_eq_iff hxb hzb).2
      ⟨hx0.trans hz0.symm, fun h1 => absurd (hx0.symm.trans h1) zero_ne_one⟩
    rw [h]
    exact mem_connectedComponentIn hzb

/-- The left half is a closed embedding of the strip. -/
theorem isClosedEmbedding_halfLeft : Topology.IsClosedEmbedding (halfLeft N) :=
  .of_continuous_injective_isClosedMap contMDiff_halfLeft.continuous injective_halfLeft
    isClosedMap_halfLeft

/-- The right half is a closed embedding of the surface. -/
theorem isClosedEmbedding_halfRight : Topology.IsClosedEmbedding (halfRight N) :=
  .of_continuous_injective_isClosedMap contMDiff_halfRight.continuous injective_halfRight
    isClosedMap_halfRight

/-- The left half carries the right line of the strip onto the middle line. -/
theorem halfLeft_image_eq_midLine :
    halfLeft N '' {p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) = 1} = midLine N := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (halfLeft_mem_midLine_iff p).2 hp
  · intro hz
    refine ⟨(⟨1, right_mem_Icc.2 zero_le_one⟩, (z : Icc (0 : ℝ) 1 × ℝ).2), rfl, ?_⟩
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    rw [coe_halfLeft, Bigon.half_zero_fst]
    exact ((mem_midLine_iff z).1 hz).symm

/-- The right half carries the left edge of the surface onto the middle line. -/
theorem halfRight_image_eq_midLine : halfRight N '' leftEdge N = midLine N := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (halfRight_mem_midLine_iff p).2 hp
  · intro hz
    refine ⟨⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, (z : Icc (0 : ℝ) 1 × ℝ).2),
      (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩, rfl, ?_⟩
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    rw [coe_halfRight, Bigon.half_one_fst]
    simpa using ((mem_midLine_iff z).1 hz).symm

/-- The two halves of the surface meet in the middle line. -/
theorem range_halfLeft_inter_range_halfRight :
    range (halfLeft N) ∩ range (halfRight N) = midLine N := by
  apply Subset.antisymm
  · rintro z ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    exact halfLeft_mem_midLine_of_eq_halfRight hq.symm
  · intro z hz
    exact ⟨image_subset_range _ _ (halfLeft_image_eq_midLine ▸ hz),
      image_subset_range _ _ (halfRight_image_eq_midLine ▸ hz)⟩

/-- **The two halves glue.**  The left half and the right half exhibit the surface as
obtained from the strip and the surface by gluing the right line of the strip to the left edge
of the surface: both maps are closed embeddings, their images cover the surface, and they meet
in the middle line. -/
theorem isBoundaryGluing_half :
    IsBoundaryGluing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (halfLeft N) (halfRight N) := by
  have h1 : ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inr rfl)
  have h0 : (⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0),
      (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩ : surface N) ∈ leftEdge N := rfl
  refine ⟨isClosedEmbedding_halfLeft, isClosedEmbedding_halfRight, ?_, _, h1, _,
    leftEdge_subset_boundary h0, ?_, ?_⟩
  · rw [← Sum.elim_range]
    exact surjective_sumElim_half.range_eq
  · rw [connectedComponentIn_boundary_strip h1, range_halfLeft_inter_range_halfRight]
    exact halfLeft_image_eq_midLine.symm
  · rw [connectedComponentIn_boundary_eq_leftEdge h0, range_halfLeft_inter_range_halfRight]
    exact halfRight_image_eq_midLine.symm

end NotchedStrip

end Skein

/-
A surface compressed along a disc in its complement is the result of surgery.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Drop
import Canon.Lemmas.Links5.Proofs.PiecesSurface
import Canon.Lemmas.Links5.Proofs.SheetSurface

/-!
# The compressed surface as the result of surgery

A surface in a patterned complex is compressed along a disc in its complement by pushing off the
lakes on the side of the disc and both copies of the disc. This is surgery: a surface with the
points and arcs of the first one becomes one with the points and arcs of the compressed surface.

## Main definitions

* `Links5.drawnSurface`: a surface drawn into a complex.

## Main results

* `Links5.exists_isDiscSurgery_compressed`: the surgery.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

/-- The surface of a pattern, drawn into the complex. -/
def drawnSurface {C : PatternedComplex} (D : C.Pattern) : Set (DrawnSpace D) :=
  {p | nearness (seesAlike_compressedRegions (D := D) isPushable_empty).isLevel p = 1}

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern} {s : Point P.count → Bool}
  {b : Bool}

/-- **The compressed surface is the result of surgery.** Draw the disc `D` into the complex cut
along the surface of `P`. Then a surface `A` that draws `P` becomes, by surgery along a disc `E` in
`D`, a surface `B` that draws the compressed surface. -/
theorem exists_isDiscSurgery_compressed (h : IsCompressor D s b) (hD : D.IsDisc) :
    ∃ A E B : Set (DrawnSpace D), E ⊆ drawnSurface D ∧ Published5.IsDiscSurgery A E B ∧
      (∃ t, DrawsPattern (oldEdge P (oldEdge D (edgePoint (arcGlue D)))) (regionMap D ⁻¹' A) P t) ∧
      ∃ t, DrawsPattern (oldEdge P (oldEdge D (edgePoint (arcGlue D)))) (regionMap D ⁻¹' B)
        h.compressed t := by
  have hS := h.coorientation.isLakeSheet_sheetLakes (b := !b)
  refine ⟨_, _, _, fun p hp => hp.1, isDiscSurgery_compressedRegions hS.pushable hS.apart hD
    fun q hq => h.mem_sheetLakes_of_lake hq, ?_, ?_⟩
  · rw [preimage_regionMap (seesAlike_pieces hS.pushable)]
    obtain ⟨t, ht⟩ := exists_drawsPattern_pieces
      (seesAlike_pieces (D := D) hS.pushable).isLevel_regionChanges hS.pushable
    exact exists_drawsPattern_of_sheetLakes h.coorientation ht
  · have hL : SeesAlike (drawnGlue D) (pushSet D s b) :=
      h.pushSet_eq ▸ seesAlike_compressedRegions hS.pushable
    have key : ∀ {L} (h : SeesAlike (drawnGlue D) L), pushSet D s b = L →
        {p | nearness h.isLevel p = 1 / 2} = {p | nearness hL.isLevel p = 1 / 2} := by
      rintro _ _ rfl
      rfl
    have hg : ∀ d, arcGlue D d ≠ d → ((C.cut P).cut D).flip d ∈ pushSet D s b := fun d hd => by
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
      rw [arcGlue_cutEquiv] at hd
      rcases u with x | q | q
      · exact (hd rfl).elim
      · rw [cut_flip]
        exact (mem_pushSet D s b _).2 trivial
      · exact (hd rfl).elim
    rw [key (seesAlike_compressedRegions hS.pushable) h.pushSet_eq, preimage_regionMap hL]
    obtain ⟨t, ht⟩ := exists_drawsPattern_pushoff hL.isLevel_regionChanges hg h.isPushable
    obtain ⟨t, ht⟩ := ht.lift h.isOnSegments
    exact ht.lift h.isOnSegments_lift

end Links5

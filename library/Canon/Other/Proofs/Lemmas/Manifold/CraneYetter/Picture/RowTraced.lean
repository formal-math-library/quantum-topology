import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegsTraced
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlocksTraced
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Rows

/-!
# The blocks of the Crane–Yetter word traced

Below the height `25` a link along the arcs of the blocks of all 4-simplices traces the row of
blocks of the word up to the first line of the sorting, and has no other double points there.

## Main definitions

* `Canon.CraneYetter.blockRowCrossings`: the crossings of the blocks of a list of 4-simplices.

## Main results

* `Canon.CraneYetter.IsBlockRow.traced_blocks`;
* `Canon.CraneYetter.IsBlockRow.exists_traced_blocks`: the row of blocks, its crossings exact.
-/

noncomputable section

namespace Canon.CraneYetter

open Set SlicedTangle
open ChainMail (rowStrands linePoint lineHeight)

attribute [local instance high] instBEqOfDecidableEq

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {κ : Type v} (ec : W.Simplex 2 → κ)

/-- On the first line a strand is at the height `25` of its leg. -/
theorem linePoint_zero_eq_rowStrand {β : Type*} [DecidableEq β] (L L' : List β) (a : β × Fin 4) :
    linePoint strandPlace L L' 0 a = rowStrand L L' a.1 a.2 25 := by
  simp [linePoint, lineHeight, ChainMail.stepStart, ChainMail.legStrand, rowStrand,
    rowLeg_eq_legPoint]

variable {B : W.Simplex 4 → BlockArcs}
  (hB : ∀ ξ, HasBlockShadow (isPositive W ξ) (B ξ))

/-- The crossings of the blocks of a list of 4-simplices. -/
def blockRowCrossings (νs : List (W.Simplex 4)) : List (E × E) :=
  νs.flatMap fun ξ => (List.finRange 10).map
    (blockCrossingPair (blockCurve (simplexPlace W) B (isPositive W) ξ) (rowTime hB ξ))

namespace IsBlockRow

variable (R : IsBlockRow (blockRow W) (capRow W) strandUp (simplexPlace W) B (fingerSide W))
  {K : Link} (hK : R.rowArcs.IsRowLink K)
  (hend : ∀ ξ, (B ξ).endAt = arcEnd (isPositive W ξ))
include R hK hend hB

omit hK hB in
/-- The ends of the block of a 4-simplex on the first line. -/
theorem map_linePoint_blockSides (ξ : W.Simplex 4) :
    (rowStrands (blockSides W ξ)).map (linePoint strandPlace (blockRow W) (capRow W) 0) =
      (blockEnds (isPositive W ξ)).map
        (endPoint (blockCurve (simplexPlace W) B (isPositive W) ξ)) := by
  rw [R.map_blockEnds ξ (hend ξ), blockSides_eq]
  exact List.map_congr_left fun a _ => linePoint_zero_eq_rowStrand _ _ a

/-- Strands on the first line are simple points. -/
theorem isSimplePoint_firstLine {ξ : W.Simplex 4} {p : E}
    (hp : p ∈ (rowStrands (blockSides W ξ)).map
      (linePoint strandPlace (blockRow W) (capRow W) 0)) : K.IsSimplePoint p := by
  rw [map_linePoint_blockSides R hend] at hp
  obtain ⟨⟨j, e⟩, -, rfl⟩ := List.mem_map.1 hp
  have h := R.isBlockTrace hK hB ξ
  refine h.simple j _ ?_ fun k hk => ?_
  · cases e <;> norm_num
  · obtain ⟨h0, h1⟩ := h.time_mem j k hk
    cases e <;> norm_num <;> linarith

/-- **The block of a 4-simplex is traced.** -/
theorem traced_block (ξ : W.Simplex 4) :
    Traced K (block (Coupon := NoCoupon κ) W ec ξ).slices []
      ((rowStrands (blockSides W ξ)).map (linePoint strandPlace (blockRow W) (capRow W) 0))
      ((List.finRange 10).map
        (blockCrossingPair (blockCurve (simplexPlace W) B (isPositive W) ξ) (rowTime hB ξ))) := by
  rw [map_linePoint_blockSides R hend]
  have h := R.isBlockTrace hK hB ξ
  by_cases hs : W.sign ξ = 1
  · have hb : isPositive W ξ = true := by simp [isPositive, hs]
    rw [show blockEnds (isPositive W ξ) = blockEnds true by rw [hb]]
    unfold block
    rw [dif_pos hs]
    exact h.traced_positiveBlock hb _ _ _ _ _ _ _ _ _ _
  · have hb : isPositive W ξ = false := by simp [isPositive, hs]
    rw [show blockEnds (isPositive W ξ) = blockEnds false by rw [hb]]
    unfold block
    rw [dif_neg hs]
    exact h.traced_negativeBlock hb _ _ _ _ _ _ _ _ _ _

/-- **A row of blocks is traced.** -/
theorem traced_blocks : ∀ νs : List (W.Simplex 4),
    Traced K (blocks (Coupon := NoCoupon κ) W ec νs).slices []
      ((rowStrands (νs.flatMap (blockSides W))).map
        (linePoint strandPlace (blockRow W) (capRow W) 0))
      (blockRowCrossings hB νs)
  | [] => .nil _
  | ξ :: νs => by
    have h₁ := traced_block ec hB R hK hend ξ
    have h₂ := (traced_blocks νs).whisker
      (l := (blockSides W ξ).flatMap (sideEnds W ec)) (r := [])
      (Pl := (rowStrands (blockSides W ξ)).map
        (linePoint strandPlace (blockRow W) (capRow W) 0)) (Pr := [])
      (by rw [← ChainMail.map_rowStrands (n := 4)
          (e := fun a => (ec (strandTriangle W a.1 a.2), strandUp a.2)) (fun y => sideEnds_eq ec y),
        List.length_map, List.length_map])
      rfl (fun p hp => isSimplePoint_firstLine hB R hK hend hp) (by simp)
    simp only [List.append_nil] at h₂
    have := h₁.append h₂
    simpa [blocks, blockRowCrossings, SlicedTangle.tensor, SlicedTangle.copy, SlicedTangle.comp,
      whiskerRight, whiskerLeft, Slice.whisker, rowStrands, List.map_flatMap] using this

/-- **The row of blocks of the word is traced with crossings in different places, and below the
height `25` every double point is one of them.** -/
theorem exists_traced_blocks :
    ∃ Xb, Traced K (blocks (Coupon := NoCoupon κ) W ec Finset.univ.toList).slices []
        ((rowStrands (blockRow W)).map (linePoint strandPlace (blockRow W) (capRow W) 0)) Xb ∧
      (∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
        ∃ z ∈ Xb, q = z.1 ∨ q = z.2) ∧
      (Xb.map fun z => groundPoint z.1).Nodup ∧ ∀ z ∈ Xb, (groundPoint z.1).2 < 25 := by
  refine ⟨blockRowCrossings hB Finset.univ.toList, traced_blocks ec hB R hK hend _,
    fun q hq hlt hd => ?_, R.crossings_nodup hB (Finset.nodup_toList _), fun z hz => ?_⟩
  · obtain ⟨ξ, k, e⟩ := R.exists_crossing hK hB hq (by simpa [groundPoint] using hlt.le) hd
    exact ⟨_, List.mem_flatMap.2 ⟨ξ, by simp, List.mem_map.2 ⟨k, by simp, rfl⟩⟩, e⟩
  · obtain ⟨ξ, -, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    linarith [crossing_le (place := simplexPlace W) hB ξ k]

end IsBlockRow

end Canon.CraneYetter

end

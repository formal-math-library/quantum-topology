import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutRegionModel

/-!
# The cones in bordisms with strands and beads cut out

A framed bordism with the strands and beads of its picture to a standard cell cut out is a product
with the cones on the links of the strands and beads up to the radial coordinate one.

## Main results

* `Supplements.mem_cutTuple_cutModel_iff`
-/

open CobordismSingularities HigherBord HigherFusion

namespace Supplements

/-- **The cones in a bordism with strands and beads cut out** reach up to the radial coordinate
one. -/
theorem mem_cutTuple_cutModel_iff {len : Fin 3 → ℕ} {m l : ℕ} {k : Fin 3 → ℕ}
    (q : PictureTuple (Cell.standard len) m k l) (i : Fin 3) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : (gapDatum len).toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z.1.1.1 (radialCoord 3 i) < 1) :
    z ∈ ((cutModel len).cutTuple q).1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
      z ∈ (gapDatum len).toShape.coneGraph i j (((cutModel len).cutTuple q).1.2 i.succ β) :=
  (cutModel len).mem_cutTuple_iff_coneGraph
    (fun _ h hz => mem_cutGraphs_iff_mem_coneGraph i j (mem_labelledRegion h) hz) q β hz

end Supplements

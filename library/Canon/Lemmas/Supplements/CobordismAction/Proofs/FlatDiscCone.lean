import Canon.CobordismSingularities.Reduction.Proofs.LoweredTime
import Canon.Lemmas.CobordismSingularities.ConeIsNeighbourhood
import Canon.Lemmas.Supplements.CobordismAction.FlatCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutDisc
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FlatFollow

/-!
# The strand cut out of a flat disc is the cone on its link

A flat disc with a strand in its middle is mapped to the strand region.  The bordism that remains
when the strand is cut out lies in the component of the cone on the link of the strand.

## Main results

* `Supplements.π₀_mk_cutTuple_flatDisc`: the statement.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open CobordismSingularities CobordismSingularities.Reduction

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

/-- No bead is cut out of the disc. -/
theorem topEmpty_cutTuple_flatDisc (v : GapStrand len) :
    TopEmpty (X := (gapDatum len).toShape) ((cutModel len).cutTuple (flatDisc v).toTuple) :=
  cutGraph_flatDisc_three v (follow_flatDisc v)

/-- The strand has radial coordinate zero and time `1 / 2`. -/
theorem strand_of_mem_cutGraph_flatDisc {v : GapStrand len} {β : Fin 1}
    {z : (gapDatum len).toShape.Graph 2 0}
    (hz : z ∈ (cutModel len).cutGraph (flatDisc v).toTuple 2 β) :
    z.1.1.1 1 = 0 ∧ z.1.1.2.1 1 = 1 / 2 := by
  obtain ⟨y, hy, rfl⟩ := (cutGraph_flatDisc_two v (follow_flatDisc v) β).subset hz
  exact ⟨congrFun hy.1 0, hy.2.2.1 1 (by norm_num)⟩

/-- The strata one by one. -/
theorem forall_stratum {P : Fin 4 → Prop} (zero : P 0) (one : P 1) (two : P 2) (three : P 3) :
    ∀ j, P j
  | 0 => zero
  | 1 => one
  | 2 => two
  | 3 => three

/-- The time of the cut disc grows with the distance from the strand. -/
theorem hasRadialTime_flatDisc (v : GapStrand len) :
    ((cutModel len).cutTuple (flatDisc v).toTuple).HasRadialTime 1 1 where
  span s := SingularityDatum.coneIntervals_span (n := 3) (k := 1) 1 s
  outer a s := (SingularityDatum.coneIntervals_outer (n := 3) (k := 1) (d := 1) le_rfl a s).imp
    (fun h => h.trans_lt (by norm_num)) fun h => lt_of_lt_of_le (by norm_num) h
  top j hj β := by
    have hj : 2 < (j : ℕ) := hj
    obtain rfl : j = 3 := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
    exact cutGraph_flatDisc_three v (follow_flatDisc v) β
  cones a j := ⟨1, one_pos, fun β z hz => mem_cutTuple_cutModel_iff (flatDisc v).toTuple a j β hz⟩
  lower d hd a j β z hz := by
    obtain rfl : d = 0 := by omega
    rw [(time_of_mem_cutGraph_flatDisc (follow_flatDisc v) hz).1]
    exact (SingularityDatum.coneIntervals_outer (n := 3) (k := 1) (d := 0) (by norm_num)
      a _).symm.imp (fun h => lt_of_lt_of_le (by norm_num) h) fun h => h.trans_lt (by norm_num)
  half_le j β z hz := (time_of_mem_cutGraph_flatDisc (follow_flatDisc v) hz).2
  near := by
    obtain ⟨δ, hδ, h⟩ := exists_radial_cutGraph_flatDisc v (follow_flatDisc v)
    refine ⟨δ, hδ, fun j β z hz ht hr => ?_⟩
    induction j using forall_stratum with
    | zero =>
      obtain ⟨τ, hτ, h₁⟩ := h β z hz ht
      refine ⟨τ, hτ, fun r w => ?_⟩
      obtain ⟨z', hz', h₂, h₃, h₄, h₅⟩ := h₁ r w
      exact ⟨z', hz', h₂, h₃, h₄, fun d hd => (show d = 2 by omega) ▸ h₅⟩
    | one => exact absurd (cutGraph_flatDisc_one v β ▸ hz) (Set.notMem_empty z)
    | two => exact absurd hr ((strand_of_mem_cutGraph_flatDisc hz).1 ▸ by norm_num)
    | three =>
      exact absurd (cutGraph_flatDisc_three v (follow_flatDisc v) β ▸ hz) (Set.notMem_empty z)
  regular j β z hz ht w := by
    induction j using forall_stratum with
    | zero =>
      obtain ⟨z', hz', h₁, h₂, h₃⟩ := exists_vector_cutGraph_flatDisc (follow_flatDisc v) hz ht w
      refine ⟨z', hz', h₁, fun d hd => ?_⟩
      obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
      exacts [h₂, h₃]
    | one => exact absurd (cutGraph_flatDisc_one v β ▸ hz) (Set.notMem_empty z)
    | two => exact absurd (strand_of_mem_cutGraph_flatDisc hz).2 ht.ne'
    | three =>
      exact absurd (cutGraph_flatDisc_three v (follow_flatDisc v) β ▸ hz) (Set.notMem_empty z)

/-- The lowered stratum of the strand is the vertex of the cone. -/
theorem lowerTuple_flatDisc_last (v : GapStrand len) (β : Fin 1) :
    (lowerTuple (topEmpty_cutTuple_flatDisc v) (-(cutPosition (strandPoint v 0) 0))).1.2
      (Fin.last 2) β = (gapDatum len).below.coneGraphs v (Fin.last 2) β :=
  ((congrArg (lowerTriple 2 (-(cutPosition (strandPoint v 0) 0)) '' ·)
    (cutGraph_flatDisc_two v (follow_flatDisc v) β)).trans (image_lowerTriple_shift _ fun _ hz =>
      ⟨hz.1, hz.2.2.2.1⟩)).trans ((gapDatum len).below.coneGraphs_last v β).symm

/-- The cut disc, lowered, is a neighbourhood of its strand. -/
theorem isConeNeighbourhood_flatDisc (v : GapStrand len) :
    (gapDatum len).below.IsConeNeighbourhood v
      (lowerTuple (topEmpty_cutTuple_flatDisc v) (-(cutPosition (strandPoint v 0) 0))) where
  toHasRadialTime := hasRadialTime_lowerTuple _ _ (hasRadialTime_flatDisc v)
  intervals := rfl
  vertex := lowerTuple_flatDisc_last v 0
  flat := ⟨1, one_pos, fun j z _ hz => by
    rw [← lowerTuple_flatDisc_last v 0]
    exact mem_lowerTuple_iff_coneGraph _ _ (i := Fin.last 1)
      (fun z hz => mem_cutTuple_cutModel_iff (flatDisc v).toTuple 1 j 0 hz) hz⟩

/-- **The cut of a flat disc with a strand lies in the component of the cone of the strand.** -/
theorem π₀_mk_cutTuple_flatDisc (v : GapStrand len) :
    SSet.π₀.mk (X := ((gapDatum len).bord.obj (1 : ℕ)).obj (op (morphismIndex 3 2)))
      ((cutModel len).cutTuple (flatDisc v).toTuple) =
      SSet.π₀.mk ((((gapDatum len).inclusion.app (1 : ℕ)).app (op (morphismIndex 3 2))).app (op ⦋0⦌)
        ((gapDatum len).below.cone v)) :=
  (π₀_mk_eq_inclusion_lowerTuple _ (topEmpty_cutTuple_flatDisc v) _).trans
    (congrArg (SSet.mapπ₀ (((gapDatum len).inclusion.app (1 : ℕ)).app (op (morphismIndex 3 2))))
      ((isConeNeighbourhood_flatDisc v).π₀_mk_eq
        ((gapDatum len).below.isConeNeighbourhood_cone v)))

end Supplements

import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Tables
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndWaypoint

/-!
# The last table is the last waypoint

The centres, the frames and the vertices of the last waypoint are integral in units of `1/6000`.

## Main results

* `Canon.CraneYetter.stage_chainTable8`: the stage of the last table is that of the last waypoint.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The first eight vertices of a tube seen from an end, in units of `1/6000`. -/
def intEndKnee (j : Fin 10) (e : Bool) (i : ℕ) : IntVec :=
  let k := (arcEnd true j e).1
  let m := (arcEnd true j e).2
  let x : ℤ := 96000 * (k : ℕ) + ![-120, -42, 42, 120] m
  let z : ℤ := ![-90, -144, -144, -90] m
  let b : ℤ := 135000 - 6000 * (3 + 3 * (layoutRank j : ℤ))
  let L : ℤ := 6000 * layoutLayer j
  [(96000 * ((k : ℕ) : ℤ), 143700, -117), (x, 143700 + ![-80, 80, -80, 80] (upSlot k m), z),
    (x, 139200, z), (x, 135000, z), (x, 132000, L), (x, 129000, L), (x, b + 3000, L),
    (x, b, L)].getD i 0

theorem intVec_intEndKnee (j : Fin 10) (e : Bool) {i : ℕ} (hi : i < 8) :
    intVec (intEndKnee j e i) = endKnee j e i := by
  have hS := courseFrom_start j e
  have hF := courseFrom_first j e
  obtain ⟨h1, h2⟩ := endSide_legAim (arcEnd true j e).1 (arcEnd true j e).2
  generalize hp : arcEnd true j e = p at hS hF h1 h2
  obtain ⟨k, m⟩ := p
  simp only [endKnee, intEndKnee, hp, hS, hF, courseFrom_depth, courseFrom_layer, slotPlace,
    endNode, endLinear_legDir]
  interval_cases i <;> ext l <;> fin_cases l <;>
    simp [intVec, endCentre, endSide, h2] <;>
    first
      | ring1
      | (rw [h1]; fin_cases m <;> simp [strandPlace] <;> ring)
      | (generalize upSlot k m = u; fin_cases u <;> simp [legRise] <;> norm_num)
      | (fin_cases m <;> simp [strandPlace] <;> ring)

theorem vertexAt_chainTable8 : ∀ j : Fin 10, ∀ i : Fin 17,
    if (i : ℕ) < 8 then chainTable8.vertexAt j i = intEndKnee j false i
    else if (i : ℕ) = 8 then
      (2 : ℤ) • chainTable8.vertexAt j i = intEndKnee j false 7 + intEndKnee j true 7
    else chainTable8.vertexAt j i = intEndKnee j true (16 - i) := by
  decide +kernel

/-- The stage of the last table is that of the last waypoint. -/
theorem stage_chainTable8 :
    (chainTable8.waypoint chainTable8_valid).stage = endWaypoint.stage := by
  refine BlockWaypoint.stage_congr _ _ (funext fun k => ?_) (funext fun k => funext fun i => ?_)
    (fun j i hi => ?_) fun j i hi => ?_
  · ext l
    fin_cases k <;> fin_cases l <;>
      simp [WaypointTable.waypoint, endWaypoint, chainTable8, endCentre, intVec] <;> norm_num
  · ext l
    fin_cases k <;> fin_cases i <;> fin_cases l <;>
      simp [WaypointTable.waypoint, endWaypoint, chainTable8, endFrame, endLinear, endSide, intVec,
        fingerSign, fingerFace] <;> norm_num
  · have h := vertexAt_chainTable8 j ⟨i, by omega⟩
    simp only [WaypointTable.waypoint, endWaypoint, endVertex] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · rw [h, intVec_intEndKnee j false h1]
    · have h' := congrArg intVec h
      rw [WaypointTable.intVec_add, intVec_intEndKnee j false (by norm_num),
        intVec_intEndKnee j true (by norm_num)] at h'
      rw [← h']
      ext l
      fin_cases l <;> simp [intVec] <;> ring
    · rw [h, intVec_intEndKnee j true (by omega)]
  · simp only [WaypointTable.waypoint, endWaypoint]
    interval_cases i <;> fin_cases j <;>
      simp [WaypointTable.gaussAt, chainTable8, intTurn, Complex.ext_iff]

end Canon.CraneYetter

end

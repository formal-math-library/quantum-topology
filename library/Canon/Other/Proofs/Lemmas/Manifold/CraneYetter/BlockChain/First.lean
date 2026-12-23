import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Tables
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStart

/-!
# The first table is the first waypoint

The vertices of the first waypoint divide segments between integer points in ratios given by
integers, and its frames are integral combinations of the edges from the centroid.

## Main results

* `Canon.CraneYetter.stage_chainTable0`: the stage of the first table is that of the first waypoint.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The five nodes of the layout in units of `1/6000`. -/
def baseTable : Fin 5 → IntVec :=
  ![(288000, 54000, 61500), (96000, 36000, 6000), (864000, 0, 0), (192000, 180000, 360000),
    (0, 0, -120000)]

theorem stereoNode_baseNodes (u : Fin 5) : stereoNode baseNodes u = intVec (baseTable u) := by
  have hB : ∀ i, baseNodes i = baseNodePoints i := fun i => rfl
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
  · rw [stereoNode_zero]
    ext l
    fin_cases l <;> simp [Fin.sum_univ_four, hB, baseNodePoints, baseTable, intVec] <;> norm_num
  · rw [stereoNode_succ, hB]
    ext l
    fin_cases i <;> fin_cases l <;> simp [baseNodePoints, baseTable, intVec] <;> norm_num

/-- A point on a segment between integer points. -/
theorem lineMap_intVec {a b p : IntVec} {n d : ℤ} (hd : d ≠ 0)
    (h : d • p = d • a + n • (b - a)) :
    AffineMap.lineMap (intVec a) (intVec b) ((n : ℝ) / d) = intVec p := by
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at h
  obtain ⟨h0, h1, h2⟩ := h
  replace h0 := congrArg (Int.cast : ℤ → ℝ) h0
  replace h1 := congrArg (Int.cast : ℤ → ℝ) h1
  replace h2 := congrArg (Int.cast : ℤ → ℝ) h2
  push_cast at h0 h1 h2
  ext l
  fin_cases l <;> simp [AffineMap.lineMap_apply_module', intVec] <;> field_simp <;> linarith

/-- The apex of the triangle of two nodes in the table. -/
def tableApex (a b : Fin 5) : IntVec :=
  baseTable 0 + (3 : ℤ) • ((baseTable a - baseTable 0) + (baseTable b - baseTable 0))

theorem chordApex_baseNodes (a b : Fin 5) :
    chordApex baseNodes a b = intVec (tableApex a b) := by
  simp only [chordApex, stereoNode_baseNodes]
  ext l
  fin_cases l <;> simp [tableApex, intVec] <;> ring

/-- The shares of the vertices on a side of a triangle, times `75`. -/
def triangleTicks (i : ℕ) : ℤ := [0, 2, 4, 6, 15, 30, 45, 60].getD i 75

/-- The shares of the vertices on a segment from the centroid, times `100`. -/
def segmentTicks (i : ℕ) : ℤ :=
  [0, 3, 6, 9, 16, 23, 30, 37, 44, 51, 58, 65, 70, 76, 84, 92].getD i 100

theorem triangleShare_eq (i : ℕ) : triangleShare i = (triangleTicks i : ℝ) / ((75 : ℤ) : ℝ) := by
  rcases Nat.lt_or_ge i 8 with h | h
  · interval_cases i <;> simp [triangleShare, triangleTicks] <;> norm_num
  · simp [triangleShare, triangleTicks, List.getD_eq_getElem?_getD, h]

theorem segmentShare_eq (i : ℕ) : segmentShare i = (segmentTicks i : ℝ) / ((100 : ℤ) : ℝ) := by
  rcases Nat.lt_or_ge i 16 with h | h
  · interval_cases i <;> simp [segmentShare, segmentTicks]
  · simp [segmentShare, segmentTicks, List.getD_eq_getElem?_getD, h]

theorem vertex_firstWaypoint_int : ∀ j : Fin 10, ∀ i : Fin 17,
    if startFace j false = 0 then (100 : ℤ) • chainTable0.vertexAt j i =
      (100 : ℤ) • baseTable 0 + segmentTicks i • (baseTable (startFace j true) - baseTable 0)
    else if startFace j true = 0 then (100 : ℤ) • chainTable0.vertexAt j i =
      (100 : ℤ) • baseTable 0 +
        segmentTicks (16 - i) • (baseTable (startFace j false) - baseTable 0)
    else if (i : ℕ) ≤ 8 then (75 : ℤ) • chainTable0.vertexAt j i =
      (75 : ℤ) • baseTable (startFace j false) + triangleTicks i •
        (tableApex (startFace j false) (startFace j true) - baseTable (startFace j false))
    else (75 : ℤ) • chainTable0.vertexAt j i =
      (75 : ℤ) • baseTable (startFace j true) + triangleTicks (16 - i) •
        (tableApex (startFace j false) (startFace j true) - baseTable (startFace j true)) := by
  decide +kernel

/-- Twice the change of a node chart along a coordinate vector. -/
def shiftTable (f : Fin 5) (i : Fin 3) : Fin 5 → ℤ :=
  f.insertNth 0 (![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] i)

theorem nodeShift_single (f : Fin 5) (i : Fin 3) (u : Fin 5) :
    nodeShift f (EuclideanSpace.single i 1) u = (shiftTable f i u : ℝ) / 2 := by
  rcases Fin.eq_self_or_eq_succAbove f u with rfl | ⟨m, rfl⟩
  · simp [nodeShift, shiftTable]
  · simp only [nodeShift, LinearMap.coe_mk, AddHom.coe_mk, shiftTable,
      Fin.insertNth_apply_succAbove]
    fin_cases i <;> fin_cases m <;> simp [nodeCoord]

/-- The linear part of the picture of a coordinate vector of a node, up to a factor. -/
def jetTable (f : Fin 5) (i : Fin 3) : IntVec :=
  shiftTable f i 1 • (baseTable 1 - baseTable 0) + shiftTable f i 2 • (baseTable 2 - baseTable 0) +
    shiftTable f i 3 • (baseTable 3 - baseTable 0) + shiftTable f i 4 • (baseTable 4 - baseTable 0)

theorem intVec_smul (n : ℤ) (p : IntVec) : intVec (n • p) = (n : ℝ) • intVec p := by
  ext l; fin_cases l <;> simp [intVec] <;> ring

theorem frame_firstWaypoint (k : Fin 5) (i : Fin 3) :
    (1200 : ℝ) • (startScale • nodeJet baseNodes (fingerFace true k) (EuclideanSpace.single i 1)) =
      intVec ((1200 : ℤ) • chainTable0.frame k i) := by
  have h : ∀ k i, (1200 : ℤ) • chainTable0.frame k i =
      if fingerFace true k = 0 then (-9 : ℤ) • jetTable (fingerFace true k) i
      else (-24 : ℤ) • jetTable (fingerFace true k) i +
        (40 * shiftTable (fingerFace true k) i 0) •
          (baseTable (fingerFace true k) - baseTable 0) := by decide +kernel
  rw [h]
  generalize fingerFace true k = f
  have hV : stereoLinear baseNodes (nodeShift f (EuclideanSpace.single i 1)) =
      (-3 / 2 : ℝ) • intVec (jetTable f i) := by
    have hb : ∀ m : Fin 4, baseNodes m = intVec (baseTable m.succ) := fun m => by
      rw [← stereoNode_succ (B := baseNodes), stereoNode_baseNodes]
    simp only [stereoLinear_apply, nodeShift_single, Fin.sum_univ_four, stereoNode_baseNodes, hb,
      jetTable, WaypointTable.intVec_add, WaypointTable.intVec_sub, intVec_smul]
    rw [show (Fin.succ 0 : Fin 5) = 1 from rfl, show (Fin.succ 1 : Fin 5) = 2 from rfl,
      show (Fin.succ 2 : Fin 5) = 3 from rfl, show (Fin.succ 3 : Fin 5) = 4 from rfl]
    module
  by_cases h0 : f = 0
  · simp only [nodeJet, if_pos h0, LinearMap.smul_apply, LinearMap.comp_apply, hV, intVec_smul,
      startScale]
    push_cast
    module
  · simp only [nodeJet, if_neg h0, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, hV, nodeShift_single, stereoNode_baseNodes,
      WaypointTable.intVec_add, WaypointTable.intVec_sub, intVec_smul, startScale]
    push_cast
    module

/-- The stage of the first table is that of the first waypoint. -/
theorem stage_chainTable0 :
    (chainTable0.waypoint chainTable0_valid).stage = firstWaypoint.stage := by
  refine BlockWaypoint.stage_congr _ _ (funext fun k => ?_) (funext fun k => funext fun i => ?_)
    (fun j i hi => ?_) fun j i hi => ?_
  · simp only [WaypointTable.waypoint, firstWaypoint, stereoNode_baseNodes]
    congr 1
    revert k; decide
  · refine (smul_right_injective E (show (1200 : ℝ) ≠ 0 by norm_num) ?_).symm
    refine (frame_firstWaypoint k i).trans ?_
    rw [intVec_smul]
    norm_num [WaypointTable.waypoint]
  · have h := vertex_firstWaypoint_int j ⟨i, by omega⟩
    simp only [WaypointTable.waypoint, firstWaypoint, firstVertex, stereoNode_baseNodes,
      chordApex_baseNodes, triangleShare_eq, segmentShare_eq] at h ⊢
    split_ifs at h ⊢ <;> exact (lineMap_intVec (by norm_num) h).symm
  · simp only [WaypointTable.waypoint, firstWaypoint, firstTurn]
    interval_cases i <;> fin_cases j <;>
      simp [WaypointTable.gaussAt, chainTable0, intTurn, firstTurnEnd, Complex.ext_iff]

end Canon.CraneYetter

end

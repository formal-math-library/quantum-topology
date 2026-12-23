import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypoint

/-!
# Waypoints given by integer tables

A waypoint is given by integers: the centres and frames of the nodes and the vertices of the
polygons in units of `1/6000`, and the turns as Gaussian integers. Of the two cross sections of a
leg six times the first and `√3` times the second are integral, so all vectors at the ends of the
tubes are integral up to these two factors.

## Main definitions

* `Canon.CraneYetter.WaypointTable`, `WaypointTable.waypoint`;
* `Canon.CraneYetter.intVec`, `intTurn`: the point and the number of a row of a table.

## Main results

* `Canon.CraneYetter.WaypointTable.endField_one`, `endField_I`: the cross sections at the ends.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Three integers. -/
abbrev IntVec := ℤ × ℤ × ℤ

/-- The point with the given coordinates in units of `1/6000`. -/
def intVec (p : IntVec) : E := !₂[(p.1 : ℝ) / 6000, (p.2.1 : ℝ) / 6000, (p.2.2 : ℝ) / 6000]

/-- The number of two integers. -/
def intTurn (g : ℤ × ℤ) : ℂ := ⟨g.1, g.2⟩

/-- The image of an integer vector under the matrix with the given columns. -/
def intFrame (N : Fin 3 → IntVec) (p : IntVec) : IntVec :=
  (p.1 * (N 0).1 + p.2.1 * (N 1).1 + p.2.2 * (N 2).1,
    p.1 * (N 0).2.1 + p.2.1 * (N 1).2.1 + p.2.2 * (N 2).2.1,
    p.1 * (N 0).2.2 + p.2.1 * (N 1).2.2 + p.2.2 * (N 2).2.2)

/-- The direction of a leg. -/
def intLegDir (m : Fin 4) : IntVec :=
  ![(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)] (strandFace true m)

/-- Six times the first cross section of a leg. -/
def intSectionOne (m : Fin 4) : IntVec :=
  ![(4, -2, -2), (4, 2, 2), (2, 4, 2), (2, 2, 4)] (strandFace true m)

/-- The second cross section of a leg times `√3`. -/
def intSectionI (m : Fin 4) : IntVec :=
  ![(0, 1, -1), (0, 1, -1), (1, 0, -1), (1, -1, 0)] (strandFace true m)

/-- A table of a waypoint. -/
structure WaypointTable where
  /-- The centres of the nodes. -/
  centre : Fin 5 → IntVec
  /-- The images of the coordinate vectors of the nodes. -/
  frame : Fin 5 → Fin 3 → IntVec
  /-- The seventeen vertices of each tube. -/
  vertex : List (List IntVec)
  /-- The seventeen turns of each tube. -/
  turn : List (List (ℤ × ℤ))

namespace WaypointTable

variable (T : WaypointTable)

/-- A vertex of a tube. -/
def vertexAt (j : Fin 10) (i : ℕ) : IntVec := (T.vertex.getD j []).getD i 0

/-- A turn of a tube. -/
def gaussAt (j : Fin 10) (i : ℕ) : ℤ × ℤ := (T.turn.getD j []).getD i 0

/-- The vertices next to the nodes are those of the legs, and the turns are still there. -/
abbrev Valid : Prop := ∀ j e, T.vertexAt j (endIndex e) = T.centre (arcEnd true j e).1 ∧
  T.vertexAt j (nextIndex e) = T.centre (arcEnd true j e).1 +
    intFrame (T.frame (arcEnd true j e).1) (intLegDir (endSlot j e)) ∧
  T.gaussAt j (endIndex e) = T.gaussAt j (nextIndex e)

theorem intVec_add (p q : IntVec) : intVec (p + q) = intVec p + intVec q := by
  ext i; fin_cases i <;> simp [intVec] <;> ring

theorem intVec_sub (p q : IntVec) : intVec (p - q) = intVec p - intVec q := by
  ext i; fin_cases i <;> simp [intVec] <;> ring

theorem intVec_intFrame (N : Fin 3 → IntVec) (p : IntVec) :
    intVec (intFrame N p) = frameMap (fun i => intVec (N i)) !₂[(p.1 : ℝ), p.2.1, p.2.2] := by
  ext i; fin_cases i <;> simp [intVec, intFrame, frameMap] <;> ring

theorem frameMap_legDir (N : Fin 3 → IntVec) (m : Fin 4) :
    frameMap (fun i => intVec (N i)) (legDir m) = intVec (intFrame N (intLegDir m)) := by
  rw [intVec_intFrame]
  congr 1
  ext i
  fin_cases i <;> fin_cases m <;> simp [legDir, nodeVector, strandFace, intLegDir]

theorem frameMap_legSection_one (N : Fin 3 → IntVec) (m : Fin 4) :
    frameMap (fun i => intVec (N i)) (legSection m 1) =
      (1 / 6 : ℝ) • intVec (intFrame N (intSectionOne m)) := by
  rw [intVec_intFrame, ← frameMap_smul]
  congr 1
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legSection, nodeVector, triangleLift, strandFace, intSectionOne, Fin.insertNth,
      Fin.succAboveCases, Fin.castPred, Fin.castLT] <;> norm_num

theorem frameMap_legSection_I (N : Fin 3 → IntVec) (m : Fin 4) :
    frameMap (fun i => intVec (N i)) (legSection m Complex.I) =
      (√3)⁻¹ • intVec (intFrame N (intSectionI m)) := by
  rw [intVec_intFrame, ← frameMap_smul]
  congr 1
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legSection, nodeVector, triangleLift, strandFace, intSectionI, Fin.insertNth,
      Fin.succAboveCases, Fin.castPred, Fin.castLT]

/-- The waypoint of a table. -/
def waypoint (h : T.Valid) : BlockWaypoint where
  centre k := intVec (T.centre k)
  frame k i := intVec (T.frame k i)
  vertex j i := intVec (T.vertexAt j i)
  turn j i := intTurn (T.gaussAt j i)
  vertex_end j e := by rw [(h j e).1]
  vertex_next j e := by rw [(h j e).2.1, intVec_add, frameMap_legDir]
  turn_end j e := by rw [(h j e).2.2]

/-- The velocity of a tube at an end. -/
def intVelocity (j : Fin 10) (e : Bool) : IntVec :=
  intFrame (T.frame (arcEnd true j e).1)
    ((if e then (-1 : ℤ) else 1) • intLegDir (endSlot j e))

/-- Six times the first cross section at an end. -/
def intFieldOne (j : Fin 10) (e : Bool) : IntVec :=
  intFrame (T.frame (arcEnd true j e).1) (intSectionOne (endSlot j e))

/-- The second cross section at an end times `√3`. -/
def intFieldI (j : Fin 10) (e : Bool) : IntVec :=
  intFrame (T.frame (arcEnd true j e).1) (intSectionI (endSlot j e))

variable (h : T.Valid)

theorem endVelocity_eq (j : Fin 10) (e : Bool) :
    (T.waypoint h).endVelocity j e = intVec (T.intVelocity j e) := by
  simp only [BlockWaypoint.endVelocity, waypoint, frameMap_legDir, intVelocity, intVec_intFrame]
  rw [← frameMap_smul]
  congr 1
  ext i
  fin_cases i <;> cases e <;> simp

theorem endField_one (j : Fin 10) (e : Bool) :
    (T.waypoint h).endField j e 1 = (1 / 6 : ℝ) • intVec (T.intFieldOne j e) :=
  frameMap_legSection_one _ _

theorem endField_I (j : Fin 10) (e : Bool) :
    (T.waypoint h).endField j e Complex.I = (√3)⁻¹ • intVec (T.intFieldI j e) :=
  frameMap_legSection_I _ _

end WaypointTable

end Canon.CraneYetter

end

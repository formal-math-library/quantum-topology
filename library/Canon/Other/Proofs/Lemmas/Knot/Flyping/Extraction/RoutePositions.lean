import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ArmPoints
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceEdges
import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelDirection

/-!
# Where the target curve is at a time

At each time a component of the routes, counted from an upper visit, is at one place of one step
of one route. There a level direction along it is within a right angle of the step.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.exists_position`
* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.curve_position`
* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.direction_pos`
* `Canon.Polygon.IsLevelDirection.inner_edge_pos`
-/

noncomputable section

open Set Function Real
open scoped RealInnerProductSpace

namespace Canon.Polygon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- **Along an edge** a level direction is at an acute angle to the edge. -/
theorem IsLevelDirection.inner_edge_pos {m : ℕ} {p : ℕ → Space} {v : ℝ → Space}
    (hv : IsLevelDirection m p v) (hm : 0 < m) (hp : ∀ k, p (k % m) = p k) (g : ℕ) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) : 0 < ⟪v (((g : ℝ) + b) / m), p (g + 1) - p g⟫ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have key := hv.acute (g % m) (Nat.mod_lt g hm) (b / m) 1
    (by rw [abs_of_nonneg (div_nonneg hb.1 hm'.le)]; exact div_le_div_of_nonneg_right hb.2 hm'.le)
    ⟨zero_le_one, le_rfl⟩ (fun _ => rfl) (fun h => absurd (div_nonneg hb.1 hm'.le) h.not_ge)
  have he : cornerVelocity m p (g % m) 1 = (m : ℝ) • (p (g + 1) - p g) := by
    have h2 : p (g % m + 1) = p (g + 1) := by rw [← hp, Nat.mod_add_mod, hp]
    simp only [cornerVelocity, bend, one_smul, add_sub_cancel, velocity, Nat.mod_mod, uniformTime,
      hp g, h2]
    congr 1
    push_cast
    field_simp
    ring
  have ht : uniformTime m (g % m) + b / m =
      ((g : ℝ) + b) / m - ((g / m : ℕ) : ℤ) * (1 : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div g m)
    push_cast at this
    rw [uniformTime, ← this, Int.cast_natCast]
    field_simp
    ring
  rw [he, ht, hv.periodic.sub_int_mul_eq, real_inner_smul_right] at key
  exact pos_of_mul_pos_right key hm'.le

end Canon.Polygon

namespace Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {E : LinkDiagram}
  {e : Fin E.numCrossings ≃ Fin D.numCrossings} {r : Fin E.numCrossings → Bool}
  {hedge : ∀ x, slotEquiv e r (E.edge x) =
    D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
  {i : Fin (hP.routeDrawing e r hedge).numPolygons} {start : ℕ} {σ : GermSchedule} {vt : ℕ → ℕ}
  (hT : hP.IsTargetTimes e r hedge i start σ vt)
include hT

/-- The offsets of the visits increase. -/
theorem strictMono_vt : StrictMono vt :=
  strictMono_nat_of_lt_succ fun n => by
    have := hT.vt_lt n
    omega

/-- **Every time has a place**: a visit, a step of the route from it and a share of the step. -/
theorem exists_position (x : ℝ) :
    ∃ (n : ℤ) (l : ℕ) (w : Fin E.numCrossings × Bool) (a : ℕ) (b : ℝ),
      l ≤ 2 * σ.halfEdges + 1 ∧
      (hP.routeDrawing e r hedge).place i (start + vt l) =
        (hP.routeDrawing e r hedge).atVisit w ∧
      vt (l + 1) = vt l + (hP.routeDrawing e r hedge).length w ∧
      startsOver e r w = decide (Even l) ∧ a < (hP.routeDrawing e r hedge).length w ∧
      b ∈ Ico (0 : ℝ) 1 ∧
      x = n + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i := by
  classical
  set m := (hP.routeDrawing e r hedge).size i
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  set p := Int.fract x * m with hp
  have hp0 : 0 ≤ p := mul_nonneg (Int.fract_nonneg x) hm.le
  have hpm : ⌊p⌋₊ < m := by
    rw [Nat.floor_lt hp0]
    exact mul_lt_of_lt_one_left hm (Int.fract_lt_one x)
  set l := Nat.findGreatest (fun l => vt l ≤ ⌊p⌋₊) (2 * σ.halfEdges + 1) with hl
  have hl1 : l ≤ 2 * σ.halfEdges + 1 := Nat.findGreatest_le _
  have hl2 : vt l ≤ ⌊p⌋₊ :=
    Nat.findGreatest_spec (P := fun l => vt l ≤ ⌊p⌋₊) (m := 0) (Nat.zero_le _)
      (by rw [hT.vt_zero]; exact Nat.zero_le _)
  have hl3 : ⌊p⌋₊ < vt (l + 1) := by
    rcases hl1.eq_or_lt with g | g
    · rw [g, show 2 * σ.halfEdges + 1 + 1 = 2 * σ.halfEdges + 2 from rfl, hT.vt_last]
      exact hpm
    · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun l => vt l ≤ ⌊p⌋₊)
        (Nat.lt_succ_self l) g)
  obtain ⟨w, hw, hlen, hov⟩ := hT.exists_visit (show l < _ by have := hT.visitCount; omega)
  refine ⟨⌊x⌋, l, w, ⌊p⌋₊ - vt l, p - ⌊p⌋₊, hl1, hw, hlen, hov, by omega,
    ⟨sub_nonneg.2 (Nat.floor_le hp0), by linarith [Nat.lt_floor_add_one p]⟩, ?_⟩
  rw [Nat.add_sub_cancel' hl2, add_sub_cancel, hp, mul_div_cancel_right₀ _ hm.ne']
  exact (Int.floor_add_fract x).symm

variable {n : ℤ} {l : ℕ} {w : Fin E.numCrossings × Bool} {a : ℕ} {b : ℝ}
  (hw : (hP.routeDrawing e r hedge).place i (start + vt l) =
    (hP.routeDrawing e r hedge).atVisit w)
  (ha : a < (hP.routeDrawing e r hedge).length w) (hb : b ∈ Icc (0 : ℝ) 1)
include hw ha hb

omit hT in
/-- **The point at a place.** -/
theorem curve_position :
    Polygon.curve ((hP.routeDrawing e r hedge).size i) ((hP.routeDrawing e r hedge).polygon i)
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0)
        ((n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i +
          (start : ℝ) / (hP.routeDrawing e r hedge).size i) =
      AffineMap.lineMap
        (P.spotPoint (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) a))
        (P.spotPoint
          (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) (a + 1))) b := by
  rw [show (n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i +
      (start : ℝ) / (hP.routeDrawing e r hedge).size i =
    (((start + vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i + (n : ℝ) * 1 by
      push_cast; ring,
    ((Polygon.curve_periodic (max · 0)).int_mul n) _,
    (hP.routeDrawing e r hedge).curve_visit_add hw ha hb]
  rfl

omit hT in
/-- **The direction at a place** is within a right angle of the step. -/
theorem direction_pos {v : ℝ → Space}
    (hv : Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size i)
      ((hP.routeDrawing e r hedge).polygon i) v) :
    0 < v ((n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i +
          (start : ℝ) / (hP.routeDrawing e r hedge).size i) 0 *
        (axisVector (P.routeStep
          (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) a)).1 +
      v ((n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i +
          (start : ℝ) / (hP.routeDrawing e r hedge).size i) 1 *
        (axisVector (P.routeStep
          (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) a)).2 := by
  set g := start + vt l + a with hg
  have key := hv.inner_edge_pos ((hP.routeDrawing e r hedge).size_pos i)
    (fun k => congrArg (hP.routeDrawing e r hedge).point
      ((hP.routeDrawing e r hedge).place_mod i k)) g hb
  rw [show (n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i +
      (start : ℝ) / (hP.routeDrawing e r hedge).size i =
    ((g : ℝ) + b) / (hP.routeDrawing e r hedge).size i + (n : ℝ) * 1 by
      rw [hg]; push_cast; ring, (hv.periodic.int_mul n) _]
  have hp : (hP.routeDrawing e r hedge).polygon i (g + 1) -
        (hP.routeDrawing e r hedge).polygon i g =
      P.spotPoint (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) (a + 1))
        - P.spotPoint
          (P.routeSpot (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) a) := by
    rw [hg, add_assoc (start + vt l),
      (hP.routeDrawing e r hedge).polygon_visit_add hw (Nat.succ_le_of_lt ha),
      (hP.routeDrawing e r hedge).polygon_visit_add hw ha.le]
    rfl
  obtain ⟨c0, c1⟩ := hP.coord_step_sub
    (x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w)) ha
  rw [hp, inner_eq_sum, c0, c1, hv.level, zero_mul, add_zero] at key
  exact key

end Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

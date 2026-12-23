import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermTarget
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.RoutePositions

/-!
# The spokes of the schedule on the arms

While the target curve is on an arm, neither angle of a schedule with target times turns past
half way to level: both strips point towards the side of the arm and are steeper than its axis.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.abs_cos_le_first`,
  `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.abs_cos_le_last`
* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.arm_pos`
-/

noncomputable section

open Set Function Real

namespace Canon.Flyping

/-- The turned level normal of a level unit vector. -/
theorem coord_angleField {V : EuclideanSpace ℝ (Fin 3)} (h2 : V 2 = 0) (hV : ‖V‖ = 1) (α : ℝ) :
    angleField (levelNormal V) V α 0 = -(cos α * V 1) ∧
      angleField (levelNormal V) V α 1 = cos α * V 0 ∧
      angleField (levelNormal V) V α 2 = sin α := by
  have h := inner_self_eq_one hV
  rw [h2] at h
  have hsq : √(V 0 ^ 2 + V 1 ^ 2) = 1 := by rw [sqrt_eq_one]; linarith
  obtain ⟨c0, c1, c2⟩ := normalVector_apply V (levelNormal V)
  refine ⟨?_, ?_, ?_⟩
  · rw [angleField_apply, c0, h2]; simp [levelNormal, hsq]
  · rw [angleField_apply, c1, h2]; simp [levelNormal, hsq]
  · rw [angleField_apply, c2]
    simp [levelNormal, hsq]
    linear_combination sin α * h

end Canon.Flyping

namespace Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A unit vector of the plane that is no normal of an axis leans less than fully across it. -/
private theorem sq_lt_one_of_axis {a b : ℝ} (hab : a * a + b * b = 1) (d : Fin 4)
    (hne : a * (axisVector d).1 + b * (axisVector d).2 ≠ 0) :
    (-b * (axisVector d).1 + a * (axisVector d).2) ^ 2 < 1 := by
  have key : ((axisVector d).1 : ℝ) ^ 2 + ((axisVector d).2 : ℝ) ^ 2 = 1 := by
    fin_cases d <;> simp [axisVector]
  nlinarith [mul_self_pos.2 hne]

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {E : LinkDiagram}
  {e : Fin E.numCrossings ≃ Fin D.numCrossings} {r : Fin E.numCrossings → Bool}
  {hedge : ∀ x, slotEquiv e r (E.edge x) =
    D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
  {i : Fin (hP.routeDrawing e r hedge).numPolygons} {start : ℕ} {σ : GermSchedule} {vt : ℕ → ℕ}
  (hT : hP.IsTargetTimes e r hedge i start σ vt)
include hT

/-- Next to a later visit both angles stand still. -/
theorem abs_cos_le_visit {l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 2 * σ.halfEdges + 2) {x : ℝ} (hx : x ≤ 1)
    (hlo : ((vt l : ℝ) - 1) / (hP.routeDrawing e r hedge).size i ≤ x)
    (hhi : x ≤ ((vt l : ℝ) + 1) / (hP.routeDrawing e r hedge).size i) (c : Bool) :
    |cos ((bif c then σ.carried else σ.companion) x)| ≤
      (-1) ^ l * sin ((bif c then σ.carried else σ.companion) x) := by
  have hv := hT.strictMono_vt
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size i :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  have h3 : (3 : ℝ) ≤ vt l := by
    have : vt 0 + 2 < vt 1 := hT.vt_lt 0
    have := hv.monotone hl
    exact_mod_cast (show 3 ≤ vt l by have := hT.vt_zero; omega)
  have hclose : σ.close < x := hT.first_edge.2.trans_le (le_trans (by gcongr; linarith) hlo)
  have hx0 : 0 ≤ x := le_trans (div_nonneg (by linarith) hm.le) hlo
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * σ.halfEdges + 1),
      ramp (σ.edgeStart j) (σ.edgeEnd j) x = d := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show d ≤ 2 * σ.halfEdges + 1 by omega))
      fun j hj hj' => ?_, Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun j hj => ?_]
    · simp
    · simp only [Finset.mem_range] at hj
      refine ramp_of_ge (σ.edgeStart_lt j (by omega))
        (((hT.later_edge j (by omega)).2.le.trans ?_).trans hlo)
      gcongr
      have := hT.vt_lt (j + 1)
      have := hv.monotone (show j + 1 + 1 ≤ d + 1 by omega)
      rw [le_sub_iff_add_le]
      exact_mod_cast (show vt (j + 1) + 2 + 1 ≤ vt (d + 1) by omega)
    · simp only [Finset.mem_range] at hj hj'
      refine ramp_of_le (σ.edgeStart_lt j (by omega))
        ((hhi.trans ?_).trans (hT.later_edge j (by omega)).1.le)
      gcongr
      have := hv.monotone (show d + 1 ≤ j + 1 by omega)
      exact_mod_cast (show vt (d + 1) + 1 ≤ vt (j + 1) + 1 by omega)
  have hfront : σ.front x = π / 2 + (2 * (σ.degree : ℝ) - 1) * π - π * d := by
    rw [σ.front_of_mem ⟨hx0, hx⟩, GermSchedule.frontBase, hsum,
      ramp_of_ge σ.twistStart_lt (σ.twistEnd_lt.le.trans hclose.le), mul_one]
  have htwist : σ.twist x = 2 * π * σ.lastVisit + π + 3 * π / 4 := by
    have h1 := σ.z_lt_twistStart
    have h2 := σ.twistStart_lt
    have h3 := σ.twistEnd_lt
    rw [σ.twist_of_mem ⟨hx0, hx⟩, σ.twistBase_of_ge le_rfl (by linarith)
      (fun h => absurd h (lt_irrefl _)), if_neg (lt_irrefl _),
      ramp_of_ge h1 (by linarith), ramp_of_ge h3 hclose.le]
    ring
  have hcar : σ.carried x = π / 2 + ((d + 1 : ℕ) : ℝ) * π +
      ((-(σ.degree : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [GermSchedule.carried, hfront]
    push_cast
    ring
  have hcom : σ.companion x = π / 4 + ((d + 1 : ℕ) : ℝ) * π +
      (((σ.lastVisit : ℤ) - σ.degree + 1 : ℤ) : ℝ) * (2 * π) := by
    rw [show σ.companion x = σ.carried x + σ.twist x by
      rw [← σ.companion_sub_twist x]; ring, hcar, htwist]
    push_cast
    ring
  have hsq : (-1 : ℝ) ^ (d + 1) * (-1) ^ (d + 1) = 1 := by
    rw [← mul_pow]; norm_num
  cases c
  · rw [cond_false, hcom, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add_nat_mul_pi,
      sin_add_nat_mul_pi, cos_pi_div_four, sin_pi_div_four, ← mul_assoc, hsq, one_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  · rw [cond_true, hcar, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add_nat_mul_pi,
      sin_add_nat_mul_pi, cos_pi_div_two, sin_pi_div_two, ← mul_assoc, hsq]
    simp

/-- On the first step from a visit both strips are steeper than its axis, upwards from an upper
visit and downwards from a lower one. -/
theorem abs_cos_le_first {l : ℕ} (hl : l ≤ 2 * σ.halfEdges + 1) {x : ℝ}
    (hlo : (vt l : ℝ) / (hP.routeDrawing e r hedge).size i ≤ x)
    (hhi : x ≤ ((vt l : ℝ) + 1) / (hP.routeDrawing e r hedge).size i) (c : Bool) :
    |cos ((bif c then σ.carried else σ.companion) x)| ≤
      (-1) ^ l * sin ((bif c then σ.carried else σ.companion) x) := by
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size i :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  rcases l.eq_zero_or_pos with rfl | hl0
  · simp only [hT.vt_zero, Nat.cast_zero, zero_div, zero_add] at hlo hhi
    have hz : x ≤ σ.z 0 := hhi.trans hT.first_edge.1.le
    have hts := (σ.z_mem (Nat.zero_le σ.lastVisit)).2
    have hc1 := σ.close_lt_one
    have h2 := σ.twistStart_lt
    have h3 := σ.twistEnd_lt
    have hcar : σ.carried x = π / 2 := by
      rw [GermSchedule.carried, σ.front_of_le hlo (by linarith [σ.close_lt]),
        ramp_of_le h2 (by linarith)]
      ring
    have ht : σ.twist x = -(π / 4) + π / 4 * (x / σ.z 0) := by
      rw [σ.twist_of_mem ⟨hlo, by linarith⟩, σ.twistBase_of_le ⟨hlo, hz⟩]
    have hcom : σ.companion x = π / 4 + π / 4 * (x / σ.z 0) := by
      rw [show σ.companion x = σ.carried x + σ.twist x by
        rw [← σ.companion_sub_twist x]; ring, hcar, ht]
      ring
    rw [pow_zero, one_mul]
    cases c
    · rw [cond_false, hcom]
      have h0 : 0 ≤ x / σ.z 0 := div_nonneg hlo σ.z_pos.le
      have h1 : x / σ.z 0 ≤ 1 := (div_le_one σ.z_pos).2 hz
      have hp := pi_pos
      rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩), ← sin_pi_div_two_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    · simp [hcar]
  · refine hT.abs_cos_le_visit hl0 (by omega) (hhi.trans ?_)
      (le_trans (by gcongr; linarith) hlo) hhi c
    rw [div_le_one hm]
    have h1 := hT.vt_lt l
    have h2 := hT.strictMono_vt.monotone (show l + 1 ≤ 2 * σ.halfEdges + 2 by omega)
    rw [hT.vt_last] at h2
    exact_mod_cast (show vt l + 1 ≤ (hP.routeDrawing e r hedge).size i by omega)

/-- On the last step to a visit both strips are steeper than its axis. -/
theorem abs_cos_le_last {l : ℕ} (hl : l ≤ 2 * σ.halfEdges + 1) {x : ℝ}
    (hlo : ((vt (l + 1) : ℝ) - 1) / (hP.routeDrawing e r hedge).size i ≤ x)
    (hhi : x ≤ (vt (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size i) (c : Bool) :
    |cos ((bif c then σ.carried else σ.companion) x)| ≤
      (-1) ^ (l + 1) * sin ((bif c then σ.carried else σ.companion) x) := by
  refine hT.abs_cos_le_visit (Nat.le_add_left 1 l) (by omega) (hhi.trans ?_) hlo
    (hhi.trans (by gcongr; linarith)) c
  rw [div_le_one (Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i))]
  have h2 := hT.strictMono_vt.monotone (show l + 1 ≤ 2 * σ.halfEdges + 2 by omega)
  rw [hT.vt_last] at h2
  exact_mod_cast h2

/-- **The spokes on an arm.** Where the curve is on an arm, both strips point to its side and are
steeper than its axis. -/
theorem arm_pos (halt : D.IsAlternating) {v : ℝ → Space}
    (hv : Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size i)
      ((hP.routeDrawing e r hedge).polygon i) v) (c : Bool) (y : Fin D.numCrossings × Fin 4)
    (x : ℝ)
    (hx : Polygon.curve ((hP.routeDrawing e r hedge).size i)
        ((hP.routeDrawing e r hedge).polygon i)
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0)
        (x + (start : ℝ) / (hP.routeDrawing e r hedge).size i) ∈
      segment ℝ (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1))) :
    0 < upperSign y * angleField
        (levelNormal (v (x + (start : ℝ) / (hP.routeDrawing e r hedge).size i)))
        (v (x + (start : ℝ) / (hP.routeDrawing e r hedge).size i))
        ((bif c then σ.carried else σ.companion) x) 2 ∧
      0 < (P.armForm y).contLinear (angleField
        (levelNormal (v (x + (start : ℝ) / (hP.routeDrawing e r hedge).size i)))
        (v (x + (start : ℝ) / (hP.routeDrawing e r hedge).size i))
        ((bif c then σ.carried else σ.companion) x)) := by
  obtain ⟨n, l, w, a, b, hl, hw, hlen, hov, ha, hb, rfl⟩ := hT.exists_position x
  set z := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) with hz
  have hlz : (hP.routeDrawing e r hedge).length w = P.routeLength z := rfl
  rw [curve_position hw ha ⟨hb.1, hb.2.le⟩] at hx
  obtain ⟨hside, haxis⟩ := hP.arm_of_step (x := z) (hlz ▸ ha) hb hx
  -- the side of the arm
  have hsz : upperSign z = (-1) ^ l := by
    have : (((z.2 : ℕ) % 2 == 1) : Bool) = decide (Even l) := hov
    rcases Nat.even_or_odd l with he | ho
    · rw [he.neg_one_pow, upperSign, if_pos]
      simpa [he] using this
    · rw [ho.neg_one_pow, upperSign, if_neg]
      simpa [Nat.not_even_iff_odd.2 ho] using this
  have hedgeSign : upperSign (D.edge z) = -upperSign z := by
    have := halt z
    unfold upperSign
    split_ifs <;> first | omega | norm_num
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size i :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  have hangle : |cos ((bif c then σ.carried else σ.companion)
        ((((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i))| ≤
      upperSign y * sin ((bif c then σ.carried else σ.companion)
        ((((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i)) := by
    rcases hside with ⟨hpos, hs⟩ | ⟨hend, hs⟩
    · rw [hs, hsz]
      refine hT.abs_cos_le_first hl ?_ ?_ c
      · refine div_le_div_of_nonneg_right ?_ hm.le
        push_cast
        linarith [hb.1, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      · refine div_le_div_of_nonneg_right ?_ hm.le
        rcases hpos with rfl | ⟨rfl, rfl⟩ <;> push_cast <;> linarith [hb.2]
    · rw [hs, hedgeSign, hsz, show (-((-1 : ℝ) ^ l)) = (-1) ^ (l + 1) by ring]
      have e' : ((vt (l + 1) : ℕ) : ℝ) = ((vt l + a : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show vt (l + 1) = vt l + a + 1 by omega)
      refine hT.abs_cos_le_last hl ?_ ?_ c <;> rw [e'] <;>
        refine div_le_div_of_nonneg_right ?_ hm.le <;> linarith [hb.1, hb.2]
  -- the direction along the arm
  have hdir := direction_pos (n := n) hw ha ⟨hb.1, hb.2.le⟩ hv
  rw [← hz] at hdir
  obtain ⟨es, ec⟩ := σ.sin_cos_add_intCast c
    ((((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i) n
  rw [add_comm ((((vt l + a : ℕ) : ℝ) + b) / _) (n : ℝ)] at es ec
  rw [← es, ← ec] at hangle
  set X := (n : ℝ) + (((vt l + a : ℕ) : ℝ) + b) / (hP.routeDrawing e r hedge).size i with hX
  set V := v (X + (start : ℝ) / (hP.routeDrawing e r hedge).size i) with hV
  have hV2 : V 2 = 0 := hv.level _
  have hV1 : V 0 * V 0 + V 1 * V 1 = 1 := by
    have := inner_self_eq_one (hv.norm_eq (X + (start : ℝ) / (hP.routeDrawing e r hedge).size i))
    rw [← hV, hV2] at this
    linarith
  set α := (bif c then σ.carried else σ.companion) X
  obtain ⟨w0, w1, w2⟩ := coord_angleField hV2 (hv.norm_eq _) α
  have hpos : 0 < upperSign y * sin α := by
    refine ((abs_nonneg _).trans hangle).lt_of_ne fun h0 => ?_
    have h1 : cos α = 0 := abs_nonpos_iff.1 (hangle.trans h0.ge)
    have h2 : sin α = 0 := by
      rcases mul_eq_zero.1 h0.symm with g | g
      · unfold upperSign at g; split_ifs at g <;> norm_num at g
      · exact g
    have := sin_sq_add_cos_sq α
    rw [h1, h2] at this
    norm_num at this
  refine ⟨by rw [w2]; exact hpos, ?_⟩
  have hlin : (P.armForm y).contLinear (angleField (levelNormal V) V α) = upperSign y * sin α +
      cos α * (-(V 1) * (axisVector (P.armDirection y)).1 +
        V 0 * (axisVector (P.armDirection y)).2) := by
    simp [armForm, heightCoord, axisCoord, w0, w1, w2]
    ring
  have hperp : |-(V 1) * (axisVector (P.armDirection y)).1 +
      V 0 * (axisVector (P.armDirection y)).2| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have hne : V 0 * (axisVector (P.armDirection y)).1 +
        V 1 * (axisVector (P.armDirection y)).2 ≠ 0 := by
      rcases haxis with g | g <;> rw [g]
      · exact hdir.ne'
      · rw [axisVector_add_two]
        push_cast
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
        intro h0
        linarith
    exact sq_lt_one_of_axis hV1 _ hne
  rw [hlin]
  rcases eq_or_ne (cos α) 0 with h0 | h0
  · simpa [h0] using hpos
  have : |cos α * (-(V 1) * (axisVector (P.armDirection y)).1 +
      V 0 * (axisVector (P.armDirection y)).2)| < |cos α| := by
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.2 h0) hperp
  linarith [(abs_lt.1 (this.trans_le hangle)).1]

end Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

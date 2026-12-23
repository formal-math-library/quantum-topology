import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ScheduleSides
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TargetArms
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion

/-!
# The spokes at the visits of the other drawing

A node at a visit of the other drawing is inside the second step of the route from the start of
the target. On a fine mesh both spokes point up around it and are one there, the carried one is
vertical and the companion passes from one side of the step to the other.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.eventually_visit`
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_visitSpokes`
-/

noncomputable section

open Set Function Real Filter Topology

namespace Canon.Flyping

/-- A continuous map that commutes with the unit shift moves little over short steps, uniformly. -/
theorem eventually_abs_sub_lt {τ : ℝ → ℝ} (hτ : Continuous τ) (hτ₁ : ∀ t, τ (t + 1) = τ t + 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, |a - b| ≤ 1 / N → |τ a - τ b| < δ := by
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hτ.continuousOn)
    δ hδ
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (lt_min hη zero_lt_one)]
    with N hN a b hab
  have hshift : ∀ t : ℝ, τ (t - ⌊a⌋) = τ t - ⌊a⌋ := fun t => by
    have hper : Periodic (fun t => τ t - t) 1 := fun t => by
      show τ (t + 1) - (t + 1) = τ t - t
      rw [hτ₁]
      ring
    have := hper.sub_int_mul_eq ⌊a⌋ (x := t)
    simp only [mul_one] at this
    linarith
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  obtain ⟨h₃, h₄⟩ := abs_le.1 hab
  have hN1 := hN.trans_le (min_le_right η 1)
  have := hu (a - ⌊a⌋) ⟨by linarith, by linarith⟩ (b - ⌊a⌋) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, sub_sub_sub_cancel_right]
        exact hab.trans_lt (hN.trans_le (min_le_left _ _)))
  rwa [hshift, hshift, Real.dist_eq, sub_sub_sub_cancel_right] at this

end Canon.Flyping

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

/-- **The spokes at a visit.** -/
theorem eventually_visit (halt : D.IsAlternating) {v : ℝ → Space}
    (hv : Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size i)
      ((hP.routeDrawing e r hedge).polygon i) v)
    {τ : ℝ → ℝ} (hτ : Continuous τ) (hτ' : StrictMono τ) (hτ₁ : ∀ t, τ (t + 1) = τ t + 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (k n : ℤ), ∀ l ≤ σ.lastVisit, τ ((k : ℝ) / N) = σ.z l + n →
      let t := fun j : ℤ => τ (j / N)
      let s := (start : ℝ) / (hP.routeDrawing e r hedge).size i
      let p := fun j => Polygon.curve ((hP.routeDrawing e r hedge).size i)
        ((hP.routeDrawing e r hedge).polygon i)
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size i)) (max · 0) (t j + s)
      let α := fun c : Bool => bif c then σ.carried else σ.companion
      let W := fun c j => angleField (levelNormal (v (t j + s))) (v (t j + s)) (α c (t j))
      ∃ K a, 0 < a ∧ a + 1 < P.routeLength (Frame.overSlot K) ∧
        p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
          (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) ∧
        (∀ c, ∀ j ∈ Icc (k - 1) (k + 1), 0 < W c j 2) ∧ W false k = W true k ∧
        (∀ d, ∀ j ∈ Icc (k - 1) (k + 1), latticeCoord 0 d (W true j) = 0) ∧
        latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (W false (k - 1)) *
          latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (W false (k + 1)) < 0 := by
  set m := (hP.routeDrawing e r hedge).size i
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  obtain ⟨w, hw, hlen, hover⟩ :=
    hT.exists_visit (show 0 < _ by have := hT.visitCount; omega)
  have hov : startsOver e r w = true := by simpa using hover
  have hslot : slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w) =
      Frame.overSlot (linkEdge e r w) := by
    rw [overSlot_linkEdge e r halt, if_pos hov]
  have hlen2 : 2 < (hP.routeDrawing e r hedge).length w := by
    have := hT.vt_lt 0
    rw [zero_add] at this hlen
    omega
  -- times that stay inside the second step, with both strips up
  obtain ⟨δ, hδ, hδ0, hδm⟩ : ∃ δ : ℝ, (∀ l ≤ σ.lastVisit,
      (∀ x ∈ Icc (σ.z l - δ) (σ.z l + δ),
        cos (σ.carried x) = 0 ∧ 0 < sin (σ.carried x) ∧ 0 < sin (σ.companion x)) ∧
      ∀ x ∈ Ico (σ.z l - δ) (σ.z l), ∀ y ∈ Ioc (σ.z l) (σ.z l + δ),
        cos (σ.companion x) * cos (σ.companion y) < 0) ∧
      0 < δ ∧ δ < min (σ.z 0 - 1 / m) (2 / m - σ.close) := by
    obtain ⟨δ, h₁, h₂⟩ := (((eventually_all_finite (Set.finite_Iic σ.lastVisit)).2
      fun l hl => σ.eventually_visit_sides hl).and
      (Ioo_mem_nhdsGT (lt_min (sub_pos.2 hT.first_edge.1) (sub_pos.2 hT.first_edge.2)))).exists
    exact ⟨δ, h₁, h₂.1, h₂.2⟩
  obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.1 hδm
  filter_upwards [eventually_abs_sub_lt hτ hτ₁ hδ0, eventually_gt_atTop 0] with N hN hN0
  intro k n l hl hk t s p α W
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  -- the times around the node
  have hnear : ∀ j ∈ Icc (k - 1) (k + 1), t j - n ∈ Icc (σ.z l - δ) (σ.z l + δ) := fun j hj => by
    have hjk : |(j : ℝ) / N - (k : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hN']
      gcongr
      have h1 : ((k : ℝ) - 1) ≤ j := by exact_mod_cast hj.1
      have h2 : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj.2
      rw [abs_le]
      constructor <;> linarith
    have := abs_lt.1 (hN _ _ hjk)
    rw [hk] at this
    constructor <;> linarith [this.1, this.2]
  have hz0 : σ.z 0 ≤ σ.z l := σ.z_le l.zero_le hl
  have hzc : σ.z l < σ.close := by
    linarith [(σ.z_mem hl).2, σ.twistStart_lt, σ.twistEnd_lt]
  -- the place on the step
  have hplace : ∀ j ∈ Icc (k - 1) (k + 1), ∃ b ∈ Ioo (0 : ℝ) 1,
      t j = (n : ℝ) + (((vt 0 + 1 : ℕ) : ℝ) + b) / m := fun j hj => by
    refine ⟨(t j - n) * m - 1, ⟨?_, ?_⟩, ?_⟩
    · have := (div_lt_iff₀ hm).1 (show (1 : ℝ) / m < t j - n by linarith [(hnear j hj).1])
      linarith
    · have := (lt_div_iff₀ hm).1 (show t j - n < (2 : ℝ) / m by linarith [(hnear j hj).2])
      linarith
    · simp [hT.vt_zero]
      field_simp
      ring
  have hW : ∀ c, ∀ j ∈ Icc (k - 1) (k + 1),
      W c j 2 = sin (α c (t j - n)) ∧ W c j 0 = -(cos (α c (t j - n)) * v (t j + s) 1) ∧
        W c j 1 = cos (α c (t j - n)) * v (t j + s) 0 := fun c j _ => by
    obtain ⟨w0, w1, w2⟩ := coord_angleField (hv.level (t j + s)) (hv.norm_eq (t j + s))
      (α c (t j))
    obtain ⟨es, ec⟩ := σ.sin_cos_add_intCast c (t j - n) n
    rw [sub_add_cancel] at es ec
    exact ⟨by rw [← es]; exact w2, by rw [← ec]; exact w0, by rw [← ec]; exact w1⟩
  have jk : k ∈ Icc (k - 1) (k + 1) := ⟨by omega, by omega⟩
  have jm : k - 1 ∈ Icc (k - 1) (k + 1) := ⟨le_rfl, by omega⟩
  have jp : k + 1 ∈ Icc (k - 1) (k + 1) := ⟨by omega, le_rfl⟩
  have htk : t k - n = σ.z l := by simp [t, hk]
  refine ⟨linkEdge e r w, 1, one_pos, ?_, ?_, fun c j hj => ?_, ?_, fun d j hj => ?_, ?_⟩
  · rw [← hslot]
    exact hlen2
  · obtain ⟨b, hb, hbt⟩ := hplace k jk
    have := curve_position (n := n) hw (show 1 < _ by omega) ⟨hb.1.le, hb.2.le⟩
    rw [hslot] at this
    show Polygon.curve _ _ _ _ (t k + s) ∈ _
    rw [hbt, this, openSegment_eq_image_lineMap]
    exact mem_image_of_mem _ hb
  · rw [(hW c j hj).1]
    cases c
    exacts [((hδ l hl).1 _ (hnear j hj)).2.2, ((hδ l hl).1 _ (hnear j hj)).2.1]
  · -- one spoke at the visit
    show angleField _ _ (σ.companion (t k)) = angleField _ _ (σ.carried (t k))
    obtain ⟨es, ec⟩ := σ.sin_cos_add_intCast false (t k - n) n
    obtain ⟨es', ec'⟩ := σ.sin_cos_add_intCast true (t k - n) n
    simp only [sub_add_cancel, cond_false, cond_true] at es ec es' ec'
    simp only [htk] at es ec es' ec'
    have htw : σ.companion (σ.z l) = σ.carried (σ.z l) + (l : ℕ) * (2 * π) := by
      rw [← σ.companion_sub_twist (σ.z l), σ.isTwistLift_twist.value l hl]
      ring
    rw [angleField, angleField, es, ec, es', ec', htw, sin_add_nat_mul_two_pi,
      cos_add_nat_mul_two_pi]
  · obtain ⟨-, w0, w1⟩ := hW true j hj
    have hc : cos (α true (t j - n)) = 0 := ((hδ l hl).1 _ (hnear j hj)).1
    simp [latticeCoord, w0, w1, hc]
  · set d := P.routeStep (Frame.overSlot (linkEdge e r w)) 1
    have hlat : ∀ j ∈ Icc (k - 1) (k + 1), latticeCoord 0 (d + 1) (W false j) =
        cos (σ.companion (t j - n)) *
          (v (t j + s) 0 * (axisVector d).1 + v (t j + s) 1 * (axisVector d).2) ∧
        0 < v (t j + s) 0 * (axisVector d).1 + v (t j + s) 1 * (axisVector d).2 := fun j hj => by
      obtain ⟨-, w0, w1⟩ := hW false j hj
      obtain ⟨b, hb, hbt⟩ := hplace j hj
      refine ⟨?_, ?_⟩
      · generalize d = d'
        fin_cases d' <;> simp [latticeCoord, axisVector, w0, w1, α]
      · have := direction_pos (n := n) hw (show 1 < _ by omega) ⟨hb.1.le, hb.2.le⟩ hv
        rw [hslot] at this
        rw [hbt]
        exact this
    obtain ⟨e₁, g₁⟩ := hlat _ jm
    obtain ⟨e₂, g₂⟩ := hlat _ jp
    have hlt : ∀ {a b : ℤ}, a < b → t a < t b := fun hab =>
      hτ' (div_lt_div_of_pos_right (Int.cast_lt.2 hab) hN')
    have hcc := (hδ l hl).2 (t (k - 1) - n)
      ⟨(hnear _ jm).1, by linarith [hlt (show k - 1 < k by omega), htk]⟩ (t (k + 1) - n)
      ⟨by linarith [hlt (show k < k + 1 by omega), htk], (hnear _ jp).2⟩
    rw [e₁, e₂, mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos hcc (mul_pos g₁ g₂)

end Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes

namespace Canon.UnorientedDiagram.Layout.IsValid

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid}

/-- **The scheduled spokes at the visits.** -/
theorem eventually_visitSpokes (halt : D.IsAlternating) {E : LinkDiagram}
    {e : Fin E.numCrossings ≃ Fin D.numCrossings} {r : Fin E.numCrossings → Bool}
    {hedge : ∀ x, slotEquiv e r (E.edge x) =
      D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
    {ι : Type*} [Finite ι] {comp : ι → Fin (hP.routeDrawing e r hedge).numPolygons}
    {start : ι → ℕ} {σ : ι → GermSchedule} {vt : ι → ℕ → ℕ}
    (hT : ∀ i, hP.IsTargetTimes e r hedge (comp i) (start i) (σ i) (vt i))
    {v : ι → ℝ → Space}
    (hv : ∀ i, Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size (comp i))
      ((hP.routeDrawing e r hedge).polygon (comp i)) (v i))
    {τ : ι → ℝ → ℝ} (hτ : ∀ i, Continuous (τ i)) (hτ' : ∀ i, StrictMono (τ i))
    (hτ₁ : ∀ i t, τ i (t + 1) = τ i t + 1)
    {ℓ : ι → ℝ → ℝ} (hℓ : ∀ i t, 0 < ℓ i t) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : ι) (k n : ℤ), ∀ l ≤ (σ i).lastVisit,
      τ i ((k : ℝ) / N) = (σ i).z l + n →
      let s := fun i => (start i : ℝ) / (hP.routeDrawing e r hedge).size (comp i)
      let p := sampled N fun i t => Polygon.curve ((hP.routeDrawing e r hedge).size (comp i))
        ((hP.routeDrawing e r hedge).polygon (comp i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (comp i))) (max · 0)
        (τ i t + s i)
      let S := stripSpokes N lam (fun i t => levelNormal (v i (τ i t + s i)))
        (fun i t => v i (τ i t + s i)) (fun i t => (σ i).companion (τ i t))
        (fun i t => (σ i).twist (τ i t)) ℓ
      ∃ K a, 0 < a ∧ a + 1 < P.routeLength (Frame.overSlot K) ∧
        p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
          (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) ∧
        (∀ c, ∀ j ∈ Icc (k - 1) (k + 1), 0 < S c i j 2) ∧ S false i k = S true i k ∧
        (∀ d, ∀ j ∈ Icc (k - 1) (k + 1), latticeCoord 0 d (S true i j) = 0) ∧
        latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k - 1)) *
          latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k + 1)) < 0 := by
  filter_upwards [eventually_all.2 fun i =>
      (hT i).eventually_visit halt (hv i) (hτ i) (hτ' i) (hτ₁ i), eventually_gt_atTop 0]
    with N hN hN0
  intro i k n l hl hk s p S
  obtain ⟨K, a, ha, ha', hp, hup, hshared, hvert, hcross⟩ := hN i k n l hl hk
  let L : ℤ → ℝ := fun j => lam / N * ℓ i (j / N)
  have hL : ∀ j, 0 < L j := fun j => mul_pos (div_pos hlam (Nat.cast_pos.2 hN0)) (hℓ i _)
  have hS : ∀ c j, S c i j = L j • angleField
      (levelNormal (v i (τ i (j / N) + s i))) (v i (τ i (j / N) + s i))
      ((bif c then (σ i).carried else (σ i).companion) (τ i (j / N))) := fun c j => by
    cases c
    · rfl
    · show _ • angleField _ _ ((σ i).companion _ - (σ i).twist _) = _
      rw [(σ i).companion_sub_twist]
      rfl
  have hlat : ∀ (d : Fin 4) (r : ℝ) (X : Space),
      latticeCoord 0 d (r • X) = r * latticeCoord 0 d X := fun d r X => by
    simp [latticeCoord]
    ring
  refine ⟨K, a, ha, ha', hp, fun c j hj => ?_, ?_, fun d j hj => ?_, ?_⟩
  · rw [hS, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (hL j) (hup c j hj)
  · rw [hS, hS]
    exact congrArg (L k • ·) hshared
  · rw [hS, hlat]
    exact mul_eq_zero_of_right _ (hvert d j hj)
  · rw [hS, hS, hlat, hlat, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (hL _) (hL _)) hcross

end Canon.UnorientedDiagram.Layout.IsValid

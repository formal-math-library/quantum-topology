import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndShape
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.EndCore

/-!
# The axes of the last stage

The axis of a tube of the last stage runs in the time of its staple, continued along the legs. In
a time given by a rounded polygon of real knots it has the shape of the cores of the last stages,
so it is injective, with regular shadow, and meets the others only at nodes.

## Main definitions

* `Canon.CraneYetter.stapleAxis`: the axis in the time of the staple;
* `Canon.CraneYetter.axisTime`: the time of the last stage;
* `Canon.CraneYetter.knotTime`: the time given by the knots.

## Main results

* `Canon.CraneYetter.endTube_axis`;
* `Canon.CraneYetter.endShaped_knot`: **the shape**.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Rounded polygons read backwards -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rounded polygon of the vertices in the opposite order is the curve run backwards. -/
theorem roundedPolygon_reverse (P : ℕ → V) (x : ℝ) :
    roundedPolygon P 16 (16 - x) = roundedPolygon (fun i => P (16 - i)) 16 x := by
  have key : ∀ i : ℕ, cornerRamp (16 - x - i) = cornerRamp (x - (16 - i : ℝ)) + (16 - x - i) :=
    fun i => by
      have := cornerRamp_sub_neg (16 - x - i)
      rw [show -(16 - x - (i : ℝ)) = x - (16 - i) by ring] at this
      linarith
  have k1 := key 1; have k2 := key 2; have k3 := key 3; have k4 := key 4; have k5 := key 5
  have k6 := key 6; have k7 := key 7; have k8 := key 8; have k9 := key 9; have k10 := key 10
  have k11 := key 11; have k12 := key 12; have k13 := key 13; have k14 := key 14; have k15 := key 15
  norm_num at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
  simp only [roundedPolygon, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  simp only [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
  module

theorem roundedPolygon_sub (a : V) (P : ℕ → V) (x : ℝ) :
    roundedPolygon (fun i => a - P i) 16 x = a - roundedPolygon P 16 x := by
  simp only [roundedPolygon, Finset.sum_range_succ, Finset.sum_range_zero]
  module

/-! ### The legs seen from the side -/

/-- Seen along the finger a leg goes to its strand on either side. -/
theorem endSide_legAim (k : Fin 5) (m : Fin 4) :
    (if fingerSign true k then (legAim (upSlot k m)).1 else -(legAim (upSlot k m)).1) =
        (strandPlace m).1 ∧
      (legAim (upSlot k m)).2 = (strandPlace m).2 + 39 / 2000 := by
  cases h : fingerSign true k <;> fin_cases m <;>
    simp [upSlot, h, legAim, strandPlace, Fin.rev] <;> norm_num

/-- The axis of a leg at a finger. -/
theorem fingerLeg_axis (p : Fin 5 × Fin 4) (t : ℝ) :
    fingerLeg p (t, 0) = !₂[16 * (p.1 : ℕ) + legReach t * (strandPlace p.2).1,
      24 - 1 / 20 - t / 75 + (1 - legUnshear t) * legReach t * (1 / 75 + legRise (upSlot p.1 p.2)),
      -39 / 2000 + legReach t * ((strandPlace p.2).2 + 39 / 2000)] := by
  obtain ⟨h1, h2⟩ := endSide_legAim p.1 p.2
  rw [fingerLeg, legChart_axis, ← h1, ← h2]
  ext i
  fin_cases i <;> cases h : fingerSign true p.1 <;> simp [endCentre, endSide, h] <;> ring

theorem legReach_mem_unit {t : ℝ} (h : 0 ≤ t) : legReach t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t (15 / 16) with h' | h'
  · rw [legReach_of_le (by linarith)]; exact ⟨h, by linarith⟩
  · obtain ⟨a, b⟩ := legReach_mem h'
    exact ⟨by linarith, b⟩

theorem legReach_pos {t : ℝ} (h : 0 < t) : 0 < legReach t := by
  rcases le_total t (15 / 16) with h' | h'
  · rw [legReach_of_le (by linarith)]; exact h
  · linarith [(legReach_mem h').1]

/-! ### The axis in the time of the staple -/

/-- The axis of a tube in the time of its staple. -/
def stapleAxis (j : Fin 10) (T : ℝ) : E :=
  if T ≤ -1 then fingerLeg (arcEnd true j false) (75 * (T + 29 / 20), 0)
  else if (layoutStaple j).length + 1 ≤ T then
    fingerLeg (arcEnd true j true) (75 * ((layoutStaple j).length + 29 / 20 - T), 0)
  else (layoutStaple j).point T

/-- The axis in the time of the staple from an end. -/
def stapleFrom (j : Fin 10) (e : Bool) (T : ℝ) : E :=
  stapleAxis j (if e then (layoutStaple j).length - T else T)

private theorem fingerLeg_eq_point (j : Fin 10) {t : ℝ} (h : 5 / 2 ≤ t) (ht : t ≤ 108) :
    fingerLeg (arcEnd true j false) (t, 0) = (layoutStaple j).point (t / 75 - 29 / 20) ∧
      fingerLeg (arcEnd true j true) (t, 0) =
        (layoutStaple j).point ((layoutStaple j).length + 29 / 20 - t / 75) := by
  obtain ⟨h1, h2⟩ := fingerLeg_eq_ribbonTube j h ht 0
  rw [h1, h2]
  simp only [mul_zero, ribbonTube, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
    positiveArcs, Staple.curve]
  refine ⟨?_, ?_⟩
  · rw [(layoutStaple j).time_of_nonpos (by linarith)]
  · rw [(layoutStaple j).time_of_one_le (by simp only [endLength]; linarith)]
    congr 1
    simp only [endLength]
    ring

/-- Up to shortly before the box the axis is the leg. -/
theorem stapleFrom_of_le (j : Fin 10) (e : Bool) {T : ℝ} (h : T ≤ -1 / 100) :
    stapleFrom j e T = fingerLeg (arcEnd true j e) (75 * (T + 29 / 20), 0) := by
  have hL := (layoutStaple j).six_le_length
  cases e
  · simp only [stapleFrom, stapleAxis, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · linarith
    · rw [(fingerLeg_eq_point j (by linarith) (by linarith)).1]
      ring_nf
  · simp only [stapleFrom, stapleAxis, ↓reduceIte]
    split_ifs with h1 h2
    · linarith
    · ring_nf
    · rw [(fingerLeg_eq_point j (by linarith) (by linarith)).2]
      ring_nf

/-- Inside the box and shortly beyond the axis is the staple seen from the end. -/
theorem stapleFrom_of_ge (j : Fin 10) (e : Bool) {T : ℝ} (h : -1 < T)
    (h' : T < (layoutStaple j).length + 1) : stapleFrom j e T = (courseFrom j e).point T := by
  cases e
  · simp [stapleFrom, stapleAxis, courseFrom, not_le.2 h, not_le.2 h']
  · simp only [stapleFrom, stapleAxis, courseFrom, ↓reduceIte, Staple.point_reverse]
    rw [if_neg (by linarith), if_neg (by linarith)]

theorem contDiff_stapleAxis (j : Fin 10) : ContDiff ℝ ∞ (stapleAxis j) := by
  refine contDiff_iff_contDiffAt.2 fun T => ?_
  have hleg : ∀ p, ContDiff ℝ ∞ fun t : ℝ => fingerLeg p (t, 0) := fun p =>
    (contDiff_fingerLeg p).comp (contDiff_id.prodMk contDiff_const)
  have hL := (layoutStaple j).six_le_length
  rcases lt_or_ge T (-1 / 2) with h | h
  · refine ((hleg (arcEnd true j false)).comp (f := fun T : ℝ => 75 * (T + 29 / 20))
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    simpa [stapleFrom] using stapleFrom_of_le j false (T := y) (by linarith [mem_Iio.1 hy])
  rcases lt_or_ge ((layoutStaple j).length + 1 / 2) T with h' | h'
  · refine ((hleg (arcEnd true j true)).comp
      (f := fun T : ℝ => 75 * ((layoutStaple j).length + 29 / 20 - T))
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with y hy
    have := stapleFrom_of_le j true (T := (layoutStaple j).length - y)
      (by linarith [mem_Ioi.1 hy])
    simp only [stapleFrom, ↓reduceIte, sub_sub_cancel] at this
    rw [this, Function.comp_apply]
    ring_nf
  · refine (layoutStaple j).contDiff_point.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < T by linarith)
      (show T < (layoutStaple j).length + 1 by linarith)] with y hy
    simpa [stapleFrom, courseFrom] using stapleFrom_of_ge j false hy.1 hy.2

/-- The time in its staple of a tube of the last stage. -/
def axisTime (j : Fin 10) (x : ℝ) : ℝ := (layoutStaple j).time (endParam x / 75 - 29 / 20)

/-- A tube of the last stage runs along the axis. -/
theorem endTube_axis (j : Fin 10) (x : ℝ) :
    endTube j (endParam x, 0) = stapleAxis j (axisTime j x) := by
  rw [axisTime]
  generalize hs : endParam x / 75 - 29 / 20 = s
  have hu : endParam x = 75 * (s + 29 / 20) := by rw [← hs]; ring
  rw [hu]
  have hL := (layoutStaple j).six_le_length
  rcases le_or_gt s (-1) with h | h
  · rw [(layoutStaple j).time_of_nonpos (by linarith), stapleAxis, if_pos h, endTube]
    split_ifs with h1 h2
    · rfl
    · simp only [endLength] at h2; linarith
    · rw [(fingerLeg_eq_point j (by linarith) (by linarith)).1]
      simp only [mul_zero, ribbonTube, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
        positiveArcs, Staple.curve]
      rw [(layoutStaple j).time_of_nonpos (by linarith)]
  rcases le_or_gt 2 s with h' | h'
  · rw [(layoutStaple j).time_of_one_le (by linarith), stapleAxis, if_neg (by linarith),
      if_pos (by linarith)]
    rw [endTube]
    split_ifs with h1 h2
    · linarith
    · simp only [endLength]; ring_nf
    · simp only [endLength] at h2
      rw [(fingerLeg_eq_point j (by linarith) (by linarith)).2]
      simp only [mul_zero, ribbonTube, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
        positiveArcs, Staple.curve]
      rw [(layoutStaple j).time_of_one_le (by linarith)]
      ring_nf
  · have a := (layoutStaple j).strictMono_time h
    have b := (layoutStaple j).strictMono_time h'
    rw [(layoutStaple j).time_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)] at a
    rw [(layoutStaple j).time_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)] at b
    rw [stapleAxis, if_neg (by linarith), if_neg (by linarith),
      endTube_middle j (by linarith) (by simp only [endLength]; linarith)]
    simp only [mul_zero, ribbonTube, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
      positiveArcs, Staple.curve]
    ring_nf

/-! ### Knots -/

/-- The first eight knots of the time of an arc. -/
def kneeTime (j : Fin 10) (i : ℕ) : ℝ :=
  ([-29 / 20, -29 / 20 + 1 / 75, -7 / 10, 0, 1 / 2, 1, (layoutStaple j).depth - 1 / 2,
    (layoutStaple j).depth + 1 / 2] : List ℝ).getD i 0

/-- The knots of the time of an arc, the middle at half its length. -/
def knot (j : Fin 10) (i : ℕ) : ℝ :=
  if i < 8 then kneeTime j i
  else if i = 8 then (layoutStaple j).length / 2
  else (layoutStaple j).length - kneeTime j (16 - i)

/-- The time given by the knots. -/
def knotTime (j : Fin 10) : ℝ → ℝ := roundedPolygon (knot j) 16

theorem knotTime_sub (j : Fin 10) (x : ℝ) :
    knotTime j (16 - x) = (layoutStaple j).length - knotTime j x := by
  rw [knotTime, roundedPolygon_reverse, ← roundedPolygon_sub]
  refine roundedPolygon_congr _ (fun i hi => ?_) x
  interval_cases i <;> simp [knot, kneeTime]
  ring

theorem knot_lt_succ (j : Fin 10) {i : ℕ} (hi : i < 16) : knot j i < knot j (i + 1) := by
  have := (layoutStaple j).three_le_depth
  have := (layoutStaple j).two_le_width
  have := (layoutStaple j).length_eq
  interval_cases i <;> simp [knot, kneeTime] <;> linarith

theorem deriv_knotTime_pos (j : Fin 10) (x : ℝ) : 0 < deriv (knotTime j) x := by
  have key : ∀ i < 16, 0 < knot j (i + 1) - knot j i := fun i hi => sub_pos.2 (knot_lt_succ j hi)
  rcases lt_or_ge x (3 / 4) with h | h
  · rw [knotTime, deriv_roundedPolygon_first _ h]; exact key 0 (by norm_num)
  rcases lt_or_ge (15 + 1 / 4) x with h' | h'
  · rw [knotTime, deriv_roundedPolygon_last _ h']; exact key 15 (by norm_num)
  obtain ⟨k, σ, hk, -, hσ, he⟩ := exists_roundedPolygon_velocity (knot j)
    (x := x) ⟨by linarith, by linarith⟩
  rw [knotTime, he]
  rcases hσ.1.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using key k (by omega)
  · have a := mul_nonneg (sub_nonneg.2 hσ.2) (key k (by omega)).le
    have b := mul_pos h0 (key (k + 1) (by omega))
    simp only [smul_eq_mul]
    linarith

theorem strictMono_knotTime (j : Fin 10) : StrictMono (knotTime j) :=
  strictMono_of_deriv_pos (deriv_knotTime_pos j)

theorem knotTime_zero (j : Fin 10) : knotTime j 0 = -29 / 20 := by
  rw [knotTime, roundedPolygon_first _ (by norm_num)]
  simp [knot, kneeTime]

/-- Half-way between knots the time is their mean. -/
theorem knotTime_half (j : Fin 10) {i : ℕ} (hi : i < 16) :
    knotTime j (i + 1 / 2) = (knot j i + knot j (i + 1)) / 2 := by
  rw [knotTime, roundedPolygon_edge _ 16 hi (.inr (by linarith)) (.inr (by linarith))]
  simp only [smul_eq_mul]
  ring

theorem knotTime_eight (j : Fin 10) : knotTime j 8 = (layoutStaple j).length / 2 := by
  have := knotTime_sub j 8
  norm_num at this
  linarith

/-- The velocity of the axis in the time given by the knots. -/
def knotVelocity (j : Fin 10) (x : ℝ) : E :=
  deriv (knotTime j) x • deriv (stapleAxis j) (knotTime j x)

theorem hasDerivAt_stapleFrom (j : Fin 10) (e : Bool) (T : ℝ) :
    HasDerivAt (stapleFrom j e) ((if e then -1 else 1 : ℝ) •
      deriv (stapleAxis j) (if e then (layoutStaple j).length - T else T)) T := by
  have hd : ∀ T, HasDerivAt (stapleAxis j) (deriv (stapleAxis j) T) T := fun T =>
    ((contDiff_stapleAxis j).differentiable (by simp) T).hasDerivAt
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact hd T
  · simp only [↓reduceIte]
    exact (hd ((layoutStaple j).length - T)).scomp T ((hasDerivAt_id T).const_sub _)

private theorem hasDerivAt_point (S : Staple) (T : ℝ) :
    HasDerivAt (fun T => S.point T 0) (S.velX T) T ∧
      HasDerivAt (fun T => S.point T 1) (S.velY T) T := by
  simp only [Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨S.hasDerivAt_posX T, S.hasDerivAt_posY T⟩

/-- The axis on a leg and its velocity in the place along the row and along the finger. -/
private theorem stapleFrom_leg_deriv (j : Fin 10) (e : Bool) {T : ℝ} (h : T < -1 / 100) :
    let p := arcEnd true j e
    let r := 1 - smoothTransition (2 * (16 * (75 * (T + 29 / 20) - (1 - turnLoss / 16))))
    let c := deriv (stapleFrom j e) T
    c 0 = 75 * (r * (strandPlace p.2).1) ∧
      c 1 = 75 * (-1 / 75 + ((1 - legUnshear (75 * (T + 29 / 20))) * r -
        deriv legUnshear (75 * (T + 29 / 20)) * legReach (75 * (T + 29 / 20))) *
          (1 / 75 + legRise (upSlot p.1 p.2))) := by
  intro p r c
  have ht : HasDerivAt (fun T : ℝ => 75 * (T + 29 / 20)) 75 T := by
    simpa using ((hasDerivAt_id T).add_const (29 / 20 : ℝ)).const_mul 75
  have hr := (hasDerivAt_legReach (75 * (T + 29 / 20))).comp T ht
  have hu := ((differentiable_legUnshear (75 * (T + 29 / 20))).hasDerivAt).comp T ht
  have heq : stapleFrom j e =ᶠ[𝓝 T] fun T => fingerLeg p (75 * (T + 29 / 20), 0) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun y hy => stapleFrom_of_le j e (le_of_lt hy)
  have hc : HasDerivAt (stapleFrom j e) c T :=
    (hasDerivAt_stapleFrom j e T).differentiableAt.hasDerivAt
  have hp : ∀ i, HasDerivAt (fun T => fingerLeg p (75 * (T + 29 / 20), 0) i) (c i) T := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt T hc).congr_of_eventuallyEq
      (heq.mono fun y hy => by simp [hy])
  have h0 := hp 0
  have h1 := hp 1
  simp only [fingerLeg_axis, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine ⟨h0.unique (((hr.mul_const _).const_add _).congr_deriv (by simp [r]; ring)),
    h1.unique ((((ht.div_const 75).const_sub _).add
      (((hu.const_sub 1).mul hr).mul_const _)).congr_deriv
      (by simp [r]; ring))⟩

/-- In the time given by the knots the axes have the shape of the cores of the last stages. -/
theorem endShaped_knot :
    EndShaped (fun j x => stapleAxis j (knotTime j x)) knotVelocity := by
  refine ⟨fun j x => ?_, fun j e x hx => ?_⟩
  · have hk := ((contDiff_roundedPolygon (knot j) 16).differentiable (by simp) x).hasDerivAt
    exact ((contDiff_stapleAxis j).differentiable (by simp) _).hasDerivAt.scomp x hk
  set T := knotTime j x with hT
  have hP : stapleAxis j (knotTime j (timeFrom e x)) = stapleFrom j e T := by
    cases e <;> simp [timeFrom, stapleFrom, T, knotTime_sub]
  have hdk : deriv (knotTime j) (timeFrom e x) = deriv (knotTime j) x := by
    cases e
    · rfl
    · have h := ((contDiff_roundedPolygon (knot j) 16).differentiable (by simp) x).hasDerivAt
      have : HasDerivAt (fun y => (layoutStaple j).length - knotTime j (16 - y))
          (deriv (knotTime j) x) x :=
        h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
          show (layoutStaple j).length - knotTime j (16 - y) = knotTime j y
          rw [knotTime_sub]; ring)
      have h2 := (((contDiff_roundedPolygon (knot j) 16).differentiable (by simp)
        (16 - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub 16)).const_sub
        (layoutStaple j).length
      have := this.unique h2
      simp [timeFrom, knotTime] at this ⊢
      linarith
  have hc : (if e then -1 else 1 : ℝ) • knotVelocity j (timeFrom e x) =
      deriv (knotTime j) x • deriv (stapleFrom j e) T := by
    rw [knotVelocity, hdk, (hasDerivAt_stapleFrom j e T).deriv, smul_comm]
    cases e <;> simp [timeFrom, T, knotTime_sub]
  rw [hP, hc]
  have hD := deriv_knotTime_pos j x
  have hm := (strictMono_knotTime j).monotone
  have hd := (layoutStaple j).three_le_depth
  have hw := (layoutStaple j).two_le_width
  have hlen := (layoutStaple j).length_eq
  have hdep : (courseFrom j e).depth = (layoutStaple j).depth := by cases e <;> rfl
  have hwid : (courseFrom j e).width = (layoutStaple j).width := by cases e <;> rfl
  have hcl : (courseFrom j e).length = (layoutStaple j).length := by cases e <;> rfl
  have k1 := knotTime_half j (i := 1) (by norm_num)
  have k2 := knotTime_half j (i := 2) (by norm_num)
  have k4 := knotTime_half j (i := 4) (by norm_num)
  have k6 := knotTime_half j (i := 6) (by norm_num)
  have k8 := knotTime_eight j
  norm_num [knot, kneeTime] at k1 k2 k4 k6
  have hT0 : -29 / 20 ≤ T := by rw [← knotTime_zero j]; exact hm hx.1
  have hT8 : T ≤ (layoutStaple j).length / 2 := by rw [← k8]; exact hm hx.2
  -- the course, from `5/2` on
  have late : 5 / 2 ≤ x → stapleFrom j e T = (courseFrom j e).point T ∧
      deriv (stapleFrom j e) T 0 = (courseFrom j e).velX T ∧
      deriv (stapleFrom j e) T 1 = (courseFrom j e).velY T := fun h => by
    have h1 : -1 < T := by linarith [hm h]
    have h2 : T < (layoutStaple j).length + 1 := by linarith
    have hp : ∀ i, HasDerivAt (fun T => (courseFrom j e).point T i)
        (deriv (stapleFrom j e) T i) T := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt T
        (hasDerivAt_stapleFrom j e T).differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h1 h2) fun y hy => by
          simp [stapleFrom_of_ge j e hy.1 hy.2])
    obtain ⟨vx, vy⟩ := hasDerivAt_point (courseFrom j e) T
    exact ⟨stapleFrom_of_ge j e h1 h2, (hp 0).unique vx, (hp 1).unique vy⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · -- the leg
    have hT1 : T < -1 / 100 := by linarith [hm h]
    set t := 75 * (T + 29 / 20) with ht
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨r0, r1⟩ := legReach_mem_unit ht0
    have hx0 : (strandPlace (arcEnd true j e).2).1 ≠ 0 := strandPlace_fst_ne_zero _
    rw [stapleFrom_of_le j e hT1.le, fingerLeg_axis, ← ht]
    have hS : legShare (arcEnd true j e) !₂[16 * ((arcEnd true j e).1 : ℕ) + legReach t *
        (strandPlace (arcEnd true j e).2).1,
        24 - 1 / 20 - t / 75 + (1 - legUnshear t) * legReach t *
          (1 / 75 + legRise (upSlot (arcEnd true j e).1 (arcEnd true j e).2)),
        -39 / 2000 + legReach t * ((strandPlace (arcEnd true j e).2).2 + 39 / 2000)] =
        legReach t := by
      simp [legShare, hx0]
    have hk : 0 ≤ 1 / 75 + legRise (upSlot (arcEnd true j e).1 (arcEnd true j e).2) ∧
        1 / 75 + legRise (upSlot (arcEnd true j e).1 (arcEnd true j e).2) ≤ 2 / 75 := by
      generalize upSlot (arcEnd true j e).1 (arcEnd true j e).2 = m
      fin_cases m <;> norm_num [legRise]
    have hu0 : 0 ≤ 1 - legUnshear t := sub_nonneg.2 (smoothTransition.le_one _)
    have hrest : 0 ≤ (1 - legUnshear t) * legReach t *
        (1 / 75 + legRise (upSlot (arcEnd true j e).1 (arcEnd true j e).2)) :=
      mul_nonneg (mul_nonneg hu0 r0) hk.1
    simp only [hS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨trivial, ⟨r0, r1⟩, fun h0 => legReach_pos ?_, fun h0 => legReach_of_ge ?_, ?_,
      fun h0 => ?_, ?_⟩
    · have := strictMono_knotTime j h0
      rw [knotTime_zero] at this
      linarith
    · linarith [hm h0]
    · linarith [hm h]
    · linarith [hm h0]
    · obtain ⟨c0, c1⟩ := stapleFrom_leg_deriv j e hT1
      simp only [PiLp.smul_apply, smul_eq_mul, c0, c1, ← ht]
      set r := 1 - smoothTransition (2 * (16 * (t - (1 - turnLoss / 16)))) with hr
      have hr0 : 0 ≤ r := sub_nonneg.2 (smoothTransition.le_one _)
      have hdu : 0 ≤ deriv legUnshear t :=
        Monotone.deriv_nonneg fun a b hab => smoothTransition.monotone (by linarith)
      have hu1 : (1 - legUnshear t) * r ≤ r :=
        mul_le_of_le_one_left hr0 (sub_le_self _ (smoothTransition.nonneg _))
      have hY : ((1 - legUnshear t) * r - deriv legUnshear t * legReach t) *
          (1 / 75 + legRise (upSlot (arcEnd true j e).1 (arcEnd true j e).2)) ≤ r * (2 / 75) :=
        (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hdu r0]) hk.1).trans
          (mul_le_mul_of_nonneg_left hk.2 hr0)
      have e2 : deriv (knotTime j) x * (75 * (r * (strandPlace (arcEnd true j e).2).1)) /
          (strandPlace (arcEnd true j e).2).1 = deriv (knotTime j) x * (75 * r) := by
        field_simp
      rw [e2]
      nlinarith [mul_pos hD (show
        (0 : ℝ) < 3 / 75 * (75 * r) - 75 * (-1 / 75 + ((1 - legUnshear t) *
        r - deriv legUnshear t * legReach t) * (1 / 75 + legRise (upSlot (arcEnd true j e).1
          (arcEnd true j e).2))) by linarith)]
  · obtain ⟨hp, -, -⟩ := late h.1
    have a := hm h.1
    have b := hm h.2
    rw [hp]
    simp only [Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Staple.posX_of_le _ (by linarith), Staple.posY_of_le _ (by linarith)]
    exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨hp, -, -⟩ := late (by linarith [h.1])
    have a := hm h.1
    have b := hm h.2
    rw [hp]
    simp only [Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Staple.posX_of_le _ (by linarith), Staple.posY_of_le _ (by linarith),
      Staple.posZ_middle _ (by linarith) (by linarith)]
    exact ⟨rfl, ⟨by linarith, by linarith⟩, rfl⟩
  · obtain ⟨hp, -, -⟩ := late (by linarith [h.1])
    have a := hm h.1
    rw [hp]
    simp only [Staple.point, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨Staple.posX_mem _ _, Staple.posY_mem_band _ (by linarith) (by linarith),
      Staple.posZ_middle _ (by linarith) (by linarith)⟩
  · -- the descent
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine lt_of_lt_of_eq (mul_pos hD ?_) (by ring : deriv (knotTime j) x *
      (sideSign (courseFrom j e).right * deriv (stapleFrom j e) T 0 -
        deriv (stapleFrom j e) T 1) = _)
    rcases le_or_gt x (5 / 2) with h2 | h2
    · have hT1 : T < -1 / 100 := by linarith [hm h2]
      have ht : 5 / 4 ≤ 75 * (T + 29 / 20) := by linarith [hm h.1]
      obtain ⟨c0, c1⟩ := stapleFrom_leg_deriv j e hT1
      obtain ⟨y, hy, hv, -⟩ :=
        exists_legVelocity_of_ge (upSlot (arcEnd true j e).1 (arcEnd true j e).2) ht
      have hr := congrArg (fun v : E => v 1) hv
      simp only [legVelocity, Matrix.cons_val_one, Matrix.cons_val] at hr
      have hr0 : smoothTransition (2 * (16 * (75 * (T + 29 / 20) - (1 - turnLoss / 16)))) = 1 :=
        smoothTransition.one_of_one_le (by linarith [turnLoss_mem.1])
      rw [c0, c1, hr0]
      rw [hr0] at hr
      simp at hr ⊢
      nlinarith
    · obtain ⟨-, c0, c1⟩ := late h2.le
      rw [c0, c1]
      have ho : (courseFrom j e).turnOut T = 0 :=
        smoothTransition.zero_of_nonpos (by linarith)
      simp [Staple.velX, Staple.velY, ho, ← mul_assoc, Staple.sideSign_mul_self]
  · obtain ⟨-, c0, -⟩ := late (by linarith [h.1])
    simp only [PiLp.smul_apply, smul_eq_mul, c0]
    have hi : 0 ≤ (courseFrom j e).turnIn T - (courseFrom j e).turnOut T :=
      sub_nonneg.2 (smoothTransition.monotone (by linarith))
    have : 0 ≤ sideSign (courseFrom j e).right * (courseFrom j e).velX T := by
      rw [Staple.velX, ← mul_assoc, Staple.sideSign_mul_self, one_mul]; exact hi
    rw [mul_left_comm]
    exact mul_nonneg hD.le this
  · obtain ⟨-, c0, -⟩ := late (by linarith [h.1])
    simp only [PiLp.smul_apply, smul_eq_mul, c0]
    have a := strictMono_knotTime j (show (13 : ℝ) / 2 < x by linarith [h.1])
    rw [mul_left_comm]
    exact mul_pos hD ((courseFrom j e).velX_pos (t := T) (by linarith) (by linarith))

end Canon.CraneYetter

end

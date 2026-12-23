import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CapCurve
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleStrip

/-!
# The spots of the circles of the surgery diagram

Every point of a circle of the diagram of surgery on a drawn closed braid is either on a lane away
from the crossings, on the strand or one of the two lines along it, or on one of six curves in a
handle: the arc over the handle, the two curves round the hole, and the three lines of the strand
under it. Different spots are different points.

## Main definitions

* `Canon.SurgeryDiagram.modelPoint`: the curves in a handle;
* `Canon.SurgeryDiagram.Spot`: the spots, with their points in space.

## Main results

* `Canon.SurgeryDiagram.Spot.point_injOn`: different spots are different points;
* `Canon.SurgeryDiagram.Spot.point_ofHandle`: near a crossing the lanes run on the handle.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open BraidSurgery (Role overPos underPos)

/-- The sign of the side of a line along a strand: `1` on the left. -/
def sideSign : Role → ℝ
  | .left => 1
  | .right => -1
  | _ => 0

/-- The roles of the strand and the lines along it. -/
def IsLine (r : Role) : Prop := r = .left ∨ r = .centre ∨ r = .right

theorem sideSign_injOn {r r' : Role} (hr : IsLine r) (hr' : IsLine r')
    (h : sideSign r = sideSign r') : r = r' := by
  rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;>
    first | rfl | norm_num [sideSign] at h

theorem abs_sideSign_le (r : Role) : |sideSign r| ≤ 1 := by cases r <;> simp [sideSign]

/-- The curves in a handle of the sign `ε`; `none` is the arc over it. -/
def modelPoint (ε : ℝ) : Option Role → ℝ → ℝ × ℝ × ℝ
  | none, p => (0, p, overHeight p)
  | some .old, p => capCurve ε p
  | some .new, p => capCurve (-ε) p
  | some r, p => (p, sideSign r / 8, 0)

/-- The place on the meridian of a curve in a handle. -/
def roleLevel (ε : ℝ) : Role → ℝ
  | .old => ε * √(3 / 10)
  | .new => -(ε * √(3 / 10))
  | r => sideSign r / 8

theorem modelPoint_zero (ε : ℝ) (r : Role) : modelPoint ε (some r) 0 = (0, roleLevel ε r, 0) := by
  cases r <;> simp [modelPoint, roleLevel, capCurve_zero]

theorem modelPoint_line (ε : ℝ) {r : Role} (hr : IsLine r) (p : ℝ) :
    modelPoint ε (some r) p = (p, sideSign r / 8, 0) := by
  rcases hr with rfl | rfl | rfl <;> rfl

theorem contDiff_modelPoint (ε : ℝ) (r : Option Role) : ContDiff ℝ ∞ (modelPoint ε r) := by
  rcases r with - | r
  · exact contDiff_const.prodMk (contDiff_id.prodMk contDiff_overHeight)
  · cases r
    · exact contDiff_capCurve _
    · exact contDiff_capCurve _
    all_goals exact contDiff_id.prodMk contDiff_const

variable {ε : ℝ}

theorem capCurve_ne_capCurve_neg (hε : ε ^ 2 = 1) (p q : ℝ) : capCurve ε p ≠ capCurve (-ε) q := by
  intro h
  have h2 := congrArg (fun P => ε * P.2.1) h
  simp only [capCurve, sheetPoint] at h2
  have hp := Real.sqrt_pos.2 (potential_cap_pos p)
  have hq := Real.sqrt_pos.2 (potential_cap_pos q)
  rw [← mul_assoc, ← mul_assoc, mul_neg, ← sq, hε] at h2
  linarith

theorem capCurve_level_ne (hε : ε ^ 2 = 1) (p : ℝ) {q w : ℝ} (hw : |w| ≤ 1 / 8) :
    capCurve ε p ≠ (q, w, 0) := fun h => by
  have h2 := capCurve_add_sq hε p
  rw [h] at h2
  have := three_tenths_le_capY p
  rw [abs_le] at hw
  nlinarith

theorem capCurve_ne_arc (hε : ε ^ 2 = 1) (p q : ℝ) : capCurve ε p ≠ (0, q, overHeight q) := by
  intro h
  have h2 := capCurve_add_sq hε p
  rw [h, overHeight_add_sq, show p = 0 from capX_eq_zero_iff.1 (congrArg Prod.fst h)] at h2
  have := three_halves_le_overLevel (q ^ 2)
  simp [capY, capBlend_eq_zero (show |(0 : ℝ)| ≤ 2 / 3 by norm_num)] at h2
  linarith

theorem arc_ne_level {q w : ℝ} (p : ℝ) (hw : |w| ≤ 1 / 8) :
    ((0 : ℝ), p, overHeight p) ≠ (q, w, 0) := fun h => by
  simp only [Prod.mk.injEq] at h
  have h1 := overHeight_add_sq p
  have := three_halves_le_overLevel (p ^ 2)
  rw [abs_le] at hw
  rw [h.2.2, h.2.1] at h1
  rw [h.2.1] at this
  nlinarith

/-- The curves in a handle are disjoint and do not meet themselves. -/
theorem modelPoint_inj (hε : ε ^ 2 = 1) {r r' : Option Role} {p p' : ℝ}
    (h : modelPoint ε r p = modelPoint ε r' p') : r = r' ∧ p = p' := by
  have hn : (-ε) ^ 2 = 1 := by rw [neg_sq, hε]
  have hl : ∀ r : Role, |sideSign r / 8| ≤ 1 / 8 := fun r => by
    have := abs_sideSign_le r
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
    linarith
  rcases r with _ | (_ | _ | _ | _ | _) <;> rcases r' with _ | (_ | _ | _ | _ | _)
  all_goals simp only [modelPoint] at h
  all_goals first
    | exact ⟨rfl, injective_capCurve hε h⟩
    | exact ⟨rfl, injective_capCurve hn h⟩
    | exact absurd h (capCurve_ne_capCurve_neg hε _ _)
    | exact absurd h.symm (capCurve_ne_capCurve_neg hε _ _)
    | exact absurd h (capCurve_ne_arc hε _ _)
    | exact absurd h.symm (capCurve_ne_arc hε _ _)
    | exact absurd h (capCurve_ne_arc hn _ _)
    | exact absurd h.symm (capCurve_ne_arc hn _ _)
    | exact absurd h (capCurve_level_ne hε _ (hl _))
    | exact absurd h.symm (capCurve_level_ne hε _ (hl _))
    | exact absurd h (capCurve_level_ne hn _ (hl _))
    | exact absurd h.symm (capCurve_level_ne hn _ (hl _))
    | exact absurd h (arc_ne_level _ (hl _))
    | exact absurd h.symm (arc_ne_level _ (hl _))
    | (simp [sideSign, Prod.mk.injEq] at h; simp [h]; done)
    | (norm_num [sideSign, Prod.mk.injEq] at h)

variable {n : ℕ} (w : BraidWord (n + 1))

/-- A spot of a circle of the diagram: on a lane, or on a curve in a handle. -/
inductive Spot
  /-- On a line along the lane from a position at a step. -/
  | lane (t : Fin (codeWord w).length) (q : Fin (n + 1)) (r : Role) (u : ℝ)
  /-- On a curve in the handle of a step. -/
  | handle (t : Fin (codeWord w).length) (r : Option Role) (p : ℝ)

/-- The distance across the plane of the lines along a strand from it. -/
def sideShift : ℝ := handleScale / 4

variable [NeZero w.length]

namespace Spot

/-- The point of a spot in the strip. -/
def strip : Spot w → ℝ × ℝ × ℝ
  | .lane t q r u => ((t : ℕ) + u, laneOf (codeWord w) t q u + sideSign r * sideShift, 0)
  | .handle t r p => toStrip w (t : ℕ) (modelPoint (handleSign (codeWord w) t) r p)

/-- The point of a spot in space. -/
def point (S : Spot w) : EuclideanSpace ℝ (Fin 3) := stripPoint w (S.strip w)

/-- The spots in use. -/
def IsValid : Spot w → Prop
  | .lane t q r u => IsLine r ∧ u ∈ Ico (0 : ℝ) 1 ∧
      ((q ≠ overPos (codeWord w) t ∧ q ≠ underPos (codeWord w) t) ∨ 3 / 32 ≤ |u - 1 / 2|)
  | .handle t r p =>
      let P := modelPoint (handleSign (codeWord w) t) r p
      |P.1| + |P.2.1| < 10 ∧ |P.1 - handleSign (codeWord w) t * P.2.1| < 6

variable {w}

/-- The step of a strip point is found from it. -/
theorem step_eq {t t' : Fin (codeWord w).length} {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) {j : ℤ} (h : ((t' : ℕ) : ℝ) + u' = (t : ℕ) + u + j * w.length) :
    t' = t ∧ u' = u := by
  have hf : (t' : ℕ) = ((t : ℕ) : ℤ) + j * w.length := by
    have h1 := congrArg Int.floor h
    rw [show ((t' : ℕ) : ℝ) + u' = u' + ((t' : ℕ) : ℤ) by push_cast; ring,
      show ((t : ℕ) : ℝ) + u + j * w.length = u + (((t : ℕ) : ℤ) + j * w.length : ℤ) by
        push_cast; ring,
      Int.floor_add_intCast, Int.floor_add_intCast, Int.floor_eq_zero_iff.2 hu,
      Int.floor_eq_zero_iff.2 hu', zero_add, zero_add] at h1
    exact h1
  have ht := codeStep_natCast w t'
  rw [hf, codeStep_add_mul, codeStep_natCast] at ht
  refine ⟨ht.symm, ?_⟩
  have : (((t' : ℕ) : ℤ) : ℝ) = (((t : ℕ) : ℤ) + j * w.length : ℤ) := by rw [hf]
  push_cast at this
  linarith

/-- Whether handle coordinates at a letter are in the box about the crossing. -/
def InBox (t : Fin (codeWord w).length) (P : ℝ × ℝ × ℝ) : Prop :=
  |P.1| + |P.2.1| < 10 ∧ |P.1 - handleSign (codeWord w) t * P.2.1| < 6

theorem exists_box_fst {t : Fin (codeWord w).length} {P : ℝ × ℝ × ℝ} (h : InBox (w := w) t P) :
    ∃ u : ℝ, |u - 1 / 2| < 3 / 32 ∧ (toStrip w (t : ℕ) P).1 = (t : ℕ) + u := by
  refine ⟨1 / 2 + handleScale * (P.1 - handleSign (codeWord w) t * P.2.1), ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < handleScale by
      norm_num [handleScale]), handleScale]
    linarith [h.2]
  · simp only [toStrip, codeStep_natCast]
    push_cast
    ring

/-- A lane is off the boxes at the crossings. -/
theorem point_lane_ne_box {t t' : Fin (codeWord w).length} {q : Fin (n + 1)} {r : Role} {u : ℝ}
    {P : ℝ × ℝ × ℝ} (h : (Spot.lane t q r u).IsValid w) (h' : InBox (w := w) t' P) :
    (Spot.lane t q r u).point w ≠ stripPoint w (toStrip w (t' : ℕ) P) := by
  intro e
  obtain ⟨e2, j, e1⟩ := (stripPoint_eq_iff w).1 e
  obtain ⟨u', hu', hτ⟩ := exists_box_fst h'
  obtain ⟨-, hu, hfar⟩ := h
  rw [hτ] at e1
  obtain ⟨rfl, rfl⟩ :=
    step_eq hu ⟨by linarith [(abs_lt.1 hu').1], by linarith [(abs_lt.1 hu').2]⟩ e1
  rcases hfar with ⟨ho, hun⟩ | hfar
  · obtain ⟨el, hb⟩ := laneX_other ho hun u'
    have hP := (abs_toStrip_sub_le w ((t' : ℕ) : ℤ) h'.1.le).2
    simp only [strip, el] at e2
    rw [codeStep_natCast, ← e2] at hP
    have h1 := abs_sideSign_le r
    rw [abs_le] at h1
    norm_num [sideShift, handleScale] at hP
    rw [abs_le] at hP
    rw [le_abs] at hb
    rcases hb with hb | hb <;> linarith
  · linarith

/-- One point is at one place in one box. -/
theorem box_inj {t t' : Fin (codeWord w).length} {P P' : ℝ × ℝ × ℝ} (h : InBox (w := w) t P)
    (h' : InBox (w := w) t' P')
    (e : stripPoint w (toStrip w (t : ℕ) P) = stripPoint w (toStrip w (t' : ℕ) P')) :
    t = t' ∧ P = P' := by
  obtain ⟨e2, j, e1⟩ := (stripPoint_eq_iff w).1 e
  obtain ⟨u, hu, hτ⟩ := exists_box_fst h
  obtain ⟨u', hu', hτ'⟩ := exists_box_fst h'
  rw [hτ, hτ'] at e1
  rw [abs_lt] at hu hu'
  obtain ⟨rfl, rfl⟩ := step_eq ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e1
  exact ⟨rfl, toStrip_injective w _ (Prod.ext (hτ.trans hτ'.symm) e2)⟩

/-- Different spots are different points. -/
theorem point_injOn {S S' : Spot w} (h : S.IsValid w) (h' : S'.IsValid w)
    (e : S.point w = S'.point w) : S = S' := by
  cases S with
  | lane t q r u =>
    cases S' with
    | handle t' r' p => exact absurd e (point_lane_ne_box h h')
    | lane t' q' r' u' =>
      obtain ⟨e2, j, e1⟩ := (stripPoint_eq_iff w).1 e
      obtain ⟨rfl, rfl⟩ := step_eq h.2.1 h'.2.1 e1
      simp only [strip, Prod.mk.injEq, and_true] at e2
      obtain rfl : q = q' := by
        by_contra hne
        obtain ⟨hnear, hcr⟩ := abs_laneX_sub (v := codeWord w) (t := t') hne (u := u') (by
          rw [show laneOf (codeWord w) t' q u' - laneOf (codeWord w) t' q' u' =
            sideShift * (sideSign r' - sideSign r) by linear_combination e2, abs_mul]
          have h1 := abs_sub (sideSign r') (sideSign r)
          have := abs_sideSign_le r
          have := abs_sideSign_le r'
          norm_num [sideShift, handleScale]
          linarith)
        rcases h.2.2 with ⟨ho, hun⟩ | hfar
        · rcases hcr with ⟨a, -⟩ | ⟨a, -⟩
          · exact ho a
          · exact hun a
        · linarith
      obtain rfl := sideSign_injOn h.1 h'.1 (by
        norm_num [sideShift, handleScale] at e2
        linarith)
      rfl
  | handle t r p =>
    cases S' with
    | lane t' q' r' u' => exact absurd e.symm (point_lane_ne_box h' h)
    | handle t' r' p' =>
      obtain ⟨rfl, hP⟩ := box_inj h h' e
      obtain ⟨rfl, rfl⟩ := modelPoint_inj (handleSign_sq _ _) hP
      rfl

/-- The curve in a handle on which a line along a crossing strand runs. -/
def handleCurve (t : Fin (codeWord w).length) (q : Fin (n + 1)) (r : Role) (τ : ℝ) :
    Option Role × ℝ :=
  let ε := handleSign (codeWord w) t
  if q = overPos (codeWord w) t then (none, -(ε * τ))
  else (some r, τ + ε * sideSign r / 8)

/-- Near a crossing the strand runs on the handle. -/
theorem point_ofHandle {t : Fin (codeWord w).length} {q : Fin (n + 1)} {r : Role} {τ : ℝ}
    (hq : q = overPos (codeWord w) t ∧ r = .centre ∨ q = underPos (codeWord w) t ∧ IsLine r)
    (hτ : |τ| ≤ 8) :
    toStrip w (t : ℕ) (modelPoint (handleSign (codeWord w) t) (handleCurve t q r τ).1
        (handleCurve t q r τ).2) =
      (((t : ℕ) : ℝ) + (1 / 2 + handleScale * τ),
        laneOf (codeWord w) t q (1 / 2 + handleScale * τ) + sideSign r * sideShift,
        if q = overPos (codeWord w) t then laneHeight (1 / 2 + handleScale * τ) else 0) := by
  have hd : diagStep (1 / 2 + handleScale * τ) = 1 / 2 + handleScale * τ := diagStep_eq_self (by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < handleScale by
      norm_num [handleScale]), handleScale]
    linarith)
  have hε := handleSign_sq (codeWord w) t
  set ε := handleSign (codeWord w) t
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
  · simp only [handleCurve, if_true, modelPoint, toStrip, codeStep_natCast, laneX_overPos, hd,
      laneHeight, add_sub_cancel_left, sideSign, overHeight, neg_sq, mul_pow]
    rw [hε, one_mul, mul_div_cancel_left₀ _ (show handleScale ≠ 0 by norm_num [handleScale])]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · push_cast
      linear_combination handleScale * τ * hε
    · show _ = _
      ring
  · simp only [handleCurve, if_neg (BraidSurgery.underPos_ne_overPos (v := codeWord w) t)]
    simp only [modelPoint_line _ hr, toStrip, codeStep_natCast, sideShift, laneX_underPos, hd,
      mul_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · push_cast
      ring
    · show _ = _
      linear_combination (handleScale * sideSign r / 8) * hε

end Spot

end Canon.SurgeryDiagram

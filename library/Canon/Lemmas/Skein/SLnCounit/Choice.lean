/-
The choices for resolving a drawing of a web into a ribbon diagram.
-/
import Canon.Lemmas.Skein.SLnCounit.Collar
import Canon.Lemmas.Skein.SLnCounit.Drawing
import Canon.Lemmas.Skein.SLnCounit.Spider
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Resolving a drawing

A vertex of a drawing is resolved with respect to a direction `up` of positive height that is
transversal to the framing there and with lifts of the angles, seen along the framing, under which
the half edges leave it.  The end pieces of the edges are then the legs of the coupons and the
continuations beyond the level `1/2`.

## Main definitions

* `Skein.SLnCounit.Choice`, `Skein.SLnCounit.Choice.IsAdapted`: the choices.
* `Skein.SLnCounit.Choice.legOrder`: the legs of a vertex in the order of their angles.
* `Skein.SLnCounit.endPiece`, `Skein.SLnCounit.endPieceFraming`: the pieces at the ends.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

/-- The vector product of space. -/
def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The basis of a vector product and its factors is right-handed. -/
theorem det3_cross_pos {a b : ℝ × ℝ × ℝ} (h : cross a b ≠ 0) : 0 < det3 (cross a b) a b := by
  have e : det3 (cross a b) a b =
      (cross a b).1 ^ 2 + (cross a b).2.1 ^ 2 + (cross a b).2.2 ^ 2 := by
    simp only [det3, cross]
    ring
  rw [e]
  by_contra hle
  apply h
  have h1 := sq_nonneg (cross a b).1
  have h2 := sq_nonneg (cross a b).2.1
  have h3 := sq_nonneg (cross a b).2.2
  exact Prod.ext ((pow_eq_zero_iff two_ne_zero).mp (by linarith : (cross a b).1 ^ 2 = 0))
    (Prod.ext ((pow_eq_zero_iff two_ne_zero).mp (by linarith : (cross a b).2.1 ^ 2 = 0))
      ((pow_eq_zero_iff two_ne_zero).mp (by linarith : (cross a b).2.2 ^ 2 = 0)))

variable {n : ℕ} {N : Net n}

/-- The outgoing velocity at an end of an edge, into the edge. -/
def Drawing.away (D : Drawing N) (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  (-outward x.2) • D.reading.vel x

/-- The legs of a vertex, numbered. -/
def Net.legEquiv (N : Net n) (v : Fin N.vertices) : Fin n ≃ N.legs v :=
  (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans (N.card_legs v))).symm

/-- A choice for resolving a drawing of a web: at every vertex an upward direction, and for every
leg an angle. -/
structure Choice (N : Net n) where
  /-- The upward directions at the vertices. -/
  up : Fin N.vertices → ℝ × ℝ × ℝ
  /-- The angles of the legs. -/
  angle : Fin N.edges × Bool → ℝ

namespace Choice

variable (C : Choice N)

/-- The legs of a vertex in the order of their angles. -/
def legOrder (v : Fin N.vertices) : Fin n ≃ N.legs v :=
  (Tuple.sort fun k => C.angle (N.legEquiv v k).1).trans (N.legEquiv v)

/-- The slope of a leg. -/
def slope (v : Fin N.vertices) (x : Fin N.edges × Bool) (h : N.attach x = .inr v) : ℝ :=
  spiderSlope n ((C.legOrder v).symm ⟨x, h⟩)

/-- The angles increase along the order of the legs. -/
theorem monotone_angle_legOrder (v : Fin N.vertices) :
    Monotone fun k => C.angle (C.legOrder v k).1 :=
  Tuple.monotone_sort (fun k => C.angle (N.legEquiv v k).1)

end Choice

/-- The frame of coordinates at a vertex with the point `p`, the upward direction `a` and the
framing `ν`. -/
def chartPoint (p a ν y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + y.1 • cross a ν + y.2.1 • a + y.2.2 • ν

/-- The coordinates of a vector in the frame of the upward direction `a` and the framing `ν`. -/
def chartCoord (a ν w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (det3 w a ν / det3 (cross a ν) a ν, det3 (cross a ν) w ν / det3 (cross a ν) a ν,
    det3 (cross a ν) a w / det3 (cross a ν) a ν)

/-- The coordinates of a vector give it back. -/
theorem chartPoint_chartCoord {a ν : ℝ × ℝ × ℝ} (h : cross a ν ≠ 0) (p w : ℝ × ℝ × ℝ) :
    chartPoint p a ν (chartCoord a ν w) = p + w := by
  have hd := (det3_cross_pos h).ne'
  simp only [chartPoint, chartCoord]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [det3]
      ring

/-- The coordinates are unique. -/
theorem chartPoint_injective {a ν : ℝ × ℝ × ℝ} (h : cross a ν ≠ 0) (p : ℝ × ℝ × ℝ) :
    Function.Injective (chartPoint p a ν) := by
  have hd := (det3_cross_pos h).ne'
  have key : ∀ y, chartCoord a ν (chartPoint p a ν y - p) = y := fun y => by
    simp only [chartPoint, chartCoord, add_sub_cancel_left, add_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      · rw [div_eq_iff hd]
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
  intro y y' e
  rw [← key y, ← key y', e]

variable (D : Drawing N) (C : Choice N)

/-- The horizontal speed of a leg. -/
def legSpeed (v : Fin N.vertices) (x : Fin N.edges × Bool) : ℝ :=
  √((chartCoord (C.up v) (D.reading.frame x) (D.away x)).1 ^ 2 +
    (chartCoord (C.up v) (D.reading.frame x) (D.away x)).2.1 ^ 2)

/-- The speed of a leg along the framing. -/
def legLift (v : Fin N.vertices) (x : Fin N.edges × Bool) : ℝ :=
  (chartCoord (C.up v) (D.reading.frame x) (D.away x)).2.2

/-- **The choice is adapted to the drawing**: the upward directions have positive height and are
transversal to the framings, the angle of a leg is that of its outgoing velocity seen along the
framing, and the angles at a vertex are different and lie in one turn. -/
structure Choice.IsAdapted : Prop where
  up_pos : ∀ v, 0 < (C.up v).2.2
  cross_ne_zero : ∀ x v, N.attach x = .inr v → cross (C.up v) (D.reading.frame x) ≠ 0
  speed_pos : ∀ x v, N.attach x = .inr v → 0 < legSpeed D C v x
  coord_eq : ∀ x v, N.attach x = .inr v →
    (chartCoord (C.up v) (D.reading.frame x) (D.away x)).1 =
        legSpeed D C v x * Real.cos (C.angle x) ∧
      (chartCoord (C.up v) (D.reading.frame x) (D.away x)).2.1 =
        legSpeed D C v x * Real.sin (C.angle x)
  window : ∀ x y v, N.attach x = .inr v → N.attach y = .inr v → x ≠ y →
    C.angle x ≠ C.angle y ∧ |C.angle x - C.angle y| < 2 * Real.pi

/-- The slot of an end point on the top. -/
def slot (m : ℕ) (i : Fin m) : ℝ :=
  ((i : ℝ) + 1) / (m + 1)

/-- The slots lie in `(0, 1)`. -/
theorem slot_mem (m : ℕ) (i : Fin m) : slot m i ∈ Ioo (0 : ℝ) 1 := by
  have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hm : (0 : ℝ) < m + 1 := by positivity
  exact ⟨by rw [slot]; positivity, (div_lt_one hm).2 (by linarith)⟩

/-- The slots increase. -/
theorem strictMono_slot (m : ℕ) : StrictMono (slot m) := fun i j h => by
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold slot
  gcongr

/-- The piece at an end of an edge, in the time `u` into the edge: a leg or a continuation. -/
def endPiece (η : ℝ) (x : Fin N.edges × Bool) (u : ℝ) : ℝ × ℝ × ℝ :=
  match h : N.attach x with
  | .inl i => collarPoint η (D.reading.pos x) (D.away x) (slot N.ends i) u
  | .inr v => chartPoint (D.reading.pos x) (C.up v) (D.reading.frame x)
      (spiderPoint η (C.slope v x h) (C.angle x) (legSpeed D C v x) (legLift D C v x) u)

/-- The framing of the piece at an end. -/
def endPieceFraming (x : Fin N.edges × Bool) (u : ℝ) : ℝ × ℝ × ℝ :=
  match N.attach x with
  | .inl _ => collarFraming (D.reading.frame x).1 (D.away x) u
  | .inr _ => D.reading.frame x

/-- The piece at an end point. -/
theorem endPiece_of_inl (η : ℝ) {x : Fin N.edges × Bool} {i : Fin N.ends}
    (h : N.attach x = .inl i) (u : ℝ) :
    endPiece D C η x u = collarPoint η (D.reading.pos x) (D.away x) (slot N.ends i) u := by
  unfold endPiece
  split <;> rename_i h' <;> rw [h] at h' <;> cases h'
  rfl

/-- The piece at a vertex. -/
theorem endPiece_of_inr (η : ℝ) {x : Fin N.edges × Bool} {v : Fin N.vertices}
    (h : N.attach x = .inr v) (u : ℝ) :
    endPiece D C η x u = chartPoint (D.reading.pos x) (C.up v) (D.reading.frame x)
      (spiderPoint η (C.slope v x h) (C.angle x) (legSpeed D C v x) (legLift D C v x) u) := by
  unfold endPiece
  split <;> rename_i h' <;> rw [h] at h' <;> cases h'
  rfl

/-- The framing at an end point. -/
theorem endPieceFraming_of_inl {x : Fin N.edges × Bool} {i : Fin N.ends}
    (h : N.attach x = .inl i) (u : ℝ) :
    endPieceFraming D x u = collarFraming (D.reading.frame x).1 (D.away x) u := by
  unfold endPieceFraming
  rw [h]

/-- The framing at a vertex. -/
theorem endPieceFraming_of_inr {x : Fin N.edges × Bool} {v : Fin N.vertices}
    (h : N.attach x = .inr v) (u : ℝ) : endPieceFraming D x u = D.reading.frame x := by
  unfold endPieceFraming
  rw [h]

variable {D C}

/-- The outgoing velocity at an end point descends. -/
theorem away_level_neg (hD : D.IsShaped) {x : Fin N.edges × Bool} {i : Fin N.ends}
    (h : N.attach x = .inl i) : (D.away x).2.2 < 0 := by
  have e := (N.attach_eq_inl x i).1 h
  subst e
  simpa [Drawing.away] using hD.end_outward i

/-- The scale is small enough for all legs. -/
def Choice.IsScale (C : Choice N) (D : Drawing N) (η : ℝ) : Prop :=
  0 < η ∧ ∀ x v, N.attach x = .inr v → SpiderScale η (legSpeed D C v x)

/-- From the time `η` on the piece is the straight end of the edge. -/
theorem endPiece_eq_line (hD : D.IsShaped) (hC : C.IsAdapted D) {η : ℝ} (hη : C.IsScale D η)
    (x : Fin N.edges × Bool) {u : ℝ} (hu : η ≤ u) :
    endPiece D C η x u = D.reading.pos x + u • D.away x := by
  cases h : N.attach x with
  | inl i =>
    rw [endPiece_of_inl D C η h]
    have e := (N.attach_eq_inl x i).1 h
    exact collarPoint_of_nonneg hη.1 (e ▸ hD.placed.end_level i) (away_level_neg hD h)
      (hη.1.le.trans hu)
  | inr v =>
    rw [endPiece_of_inr D C η h, spiderPoint_of_le (hη.2 x v h) hu]
    obtain ⟨e1, e2⟩ := hC.coord_eq x v h
    have key := chartPoint_chartCoord (hC.cross_ne_zero x v h) 0 (D.away x)
    set w := chartCoord (C.up v) (D.reading.frame x) (D.away x) with hw
    have hwv : w = (legSpeed D C v x * Real.cos (C.angle x),
        legSpeed D C v x * Real.sin (C.angle x), legLift D C v x) :=
      Prod.ext e1 (Prod.ext e2 rfl)
    rw [zero_add, hwv] at key
    rw [← key]
    simp only [chartPoint, zero_add, smul_add, smul_smul]
    module

/-- At an end point the piece is straight from the start. -/
theorem endPieceFraming_eq (hD : D.IsShaped) (x : Fin N.edges × Bool) {u : ℝ} (hu : 0 ≤ u) :
    endPieceFraming D x u = D.reading.frame x := by
  cases h : N.attach x with
  | inl i =>
    rw [endPieceFraming_of_inl D h, collarFraming_of_nonneg (away_level_neg hD h) hu]
    obtain ⟨r, -, hr⟩ := hD.placed.end_framing i
    rw [(N.attach_eq_inl x i).1 h] at hr
    rw [hr]
  | inr v => exact endPieceFraming_of_inr D h u

end Skein.SLnCounit

end

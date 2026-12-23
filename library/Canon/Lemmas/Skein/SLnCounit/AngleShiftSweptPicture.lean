/-
Pictures of legs with the last one swept round the vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftLoopCurve

/-!
# Swept pictures

In the pictures of this file the last leg runs round the vertex before it follows the line with
the coordinate `-1/2`, and the others run down lines between it and the vertex.  In the final
picture the coupon, the start of the loop and the first parts of the lines are slid to the places
of a row swept over the top of its coupon.

## Main definitions

* `Skein.SLnCounit.loopPicture`: rays moved by `t` to the angles of the loop and the lines, with
  the distance moved by `μ` to that of the loop.
* `Skein.SLnCounit.sweptPicture`: the loop and the lines slid by `t` to the swept row.
* `Skein.SLnCounit.rowPlace`, `Skein.SLnCounit.layerPlace`: the places of a row of letters
  bracketed from the left with the empty row on its right, and in the layer of a swept coupon.
-/

open Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- A distance for the last leg that increases from the start and joins that on the line. -/
def loopRadius (s : ℝ) : ℝ :=
  (1 - smoothStep 1 (11 / 10) s) * (7 / 60 + 1 / 5 * (s + 2 / 15)) +
    smoothStep 1 (11 / 10) s * lineRadius (-1 / 2) s

/-- The distance moved by `μ` to that of the loop. -/
def sweptRadius (μ s : ℝ) : ℝ :=
  (1 - μ) * loopRadius s +
    μ * ((1 - smoothStep 2 3 s) * √(loopSq (s + 2 / 15)) + smoothStep 2 3 s * s)

/-- The angle of the last leg moved by `t` from the downward direction to that of the loop. -/
def loopMix (t s : ℝ) : ℝ :=
  (1 - t) * -(π / 2) + t * loopAngle (s + 2 / 15)

variable {m : ℕ}

/-- The picture of lines and a loop, their angles moved by `t` from those of rays, and the
distance on the loop by `μ` from an increasing one. -/
def loopPicture (θ : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (t μ : ℝ) : LegPicture (m + 1) where
  corner := (-7 / 16, -7 / 60)
  width := 1 / 2
  height := 1 / 48
  place k := 2 * (Fin.snoc (α := fun _ => ℝ) (fun k => rowCoord (y k)) 0 k + 7 / 16)
  start := Fin.snoc (α := fun _ => ℝ) (fun _ => 67 / 60) (-2 / 15)
  curve := Fin.snoc (α := fun _ => ℝ → ℝ × ℝ)
    (fun k s => polarPoint (lineRadius (rowCoord (y k)) s) (turnTo (θ k.castSucc)
      (lineMix (rowCoord (y k)) (7 / 60) t s) (lineRadius (rowCoord (y k)) s)))
    (fun s => polarPoint (sweptRadius μ s)
      (turnTo (θ (Fin.last m)) (loopMix t s) (sweptRadius μ s)))

/-- The horizontal coordinate of the swept leg at the time `u` from its start. -/
def loopTrack (u : ℝ) : ℝ :=
  1 / 32 + 1 / 32 * smoothStep (1 / 144) (2 / 144) u - 1 / 16 * smoothStep (2 / 48) (3 / 48) u +
    1 / 4 * cupStep u - 1 / 8 * smoothStep (3 / 4) (19 / 24) u - 1 / 2 * capStep u -
    1 / 8 * smoothStep (62 / 48) (63 / 48) u

/-- The slide of the loop. -/
def loopShift (s : ℝ) : ℝ :=
  loopTrack (s + 2 / 15) - (loopPoint (s + 2 / 15)).1

/-- The place on the coupon of the swept row of a leg with the place `g` in its layer. -/
def couponPlace (g : ℝ) : ℝ :=
  g / 2 + 5 / 16

/-- The slide of a line with the places `b` in the row and `g` in the layer. -/
def sweepSlide (b g s : ℝ) : ℝ :=
  (g - b) * smoothStep (25 / 48) (26 / 48) (17 / 10 - s) +
    (couponPlace g - g) * smoothStep (82 / 144) (83 / 144) (17 / 10 - s)

/-- The loop and the lines, slid by `t` to the swept row with the places `y` in the row and `g`
in the layer of the coupon. -/
def sweptPicture (θ : Fin (m + 1) → ℝ) (y g : Fin m → ℝ) (t : ℝ) : LegPicture (m + 1) where
  corner := (-7 / 16 + t * (3 / 8), -7 / 60)
  width := 1 / 2 - t * (3 / 8)
  height := 1 / 48
  place k := (Fin.snoc (α := fun _ => ℝ)
    (fun k => rowCoord (y k) + t * (couponPlace (g k) - y k)) (t * (1 / 32)) k -
      (-7 / 16 + t * (3 / 8))) / (1 / 2 - t * (3 / 8))
  start := Fin.snoc (α := fun _ => ℝ) (fun _ => 67 / 60) (-2 / 15)
  curve := Fin.snoc (α := fun _ => ℝ → ℝ × ℝ)
    (fun k s => (loopPicture θ y 1 1).curve k.castSucc s + (t * sweepSlide (y k) (g k) s, 0))
    (fun s => (loopPicture θ y 1 1).curve (Fin.last m) s + (t * loopShift s, 0))

/-- The places of the other legs: in the row between `5/16` and `1/2`, and in the layer of the
coupon between `1/2` and `5/8`. -/
structure IsSweptRow (y g : Fin m → ℝ) : Prop where
  row_mem : ∀ k, y k ∈ Ico (5 / 16 : ℝ) (1 / 2)
  row_strictMono : StrictMono y
  layer_mem : ∀ k, g k ∈ Ioo (1 / 2 : ℝ) (5 / 8)
  layer_strictMono : StrictMono g

/-- The place of the letter `k` in the left half of a row bracketed from the left. -/
def rowPlace (k : ℕ) : ℝ :=
  1 / 2 - 3 / 8 * (1 / 2) ^ k

/-- The place of the letter `k` of a row in the layer of the swept coupon. -/
def layerPlace (k : ℕ) : ℝ :=
  1 / 2 + (1 - 3 / 4 * (1 / 2) ^ k) / 8

/-- The places of a row are a row. -/
theorem isRow_rowPlace (n : ℕ) : IsRow fun k : Fin n => rowPlace k := by
  refine ⟨fun k => ?_, fun k l h => ?_⟩
  · have h0 : (0 : ℝ) < (1 / 2) ^ (k : ℕ) := by positivity
    have h1 : ((1 : ℝ) / 2) ^ (k : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> simp only [rowPlace] <;> linarith
  · have : ((1 : ℝ) / 2) ^ (l : ℕ) < (1 / 2) ^ (k : ℕ) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
    simp only [rowPlace]
    linarith

/-- The places of the legs after the first are a swept row. -/
theorem isSweptRow_rowPlace (m : ℕ) :
    IsSweptRow (fun k : Fin m => rowPlace (k + 1)) fun k : Fin m => layerPlace k := by
  have hpow : ∀ k l : Fin m, k < l → ((1 : ℝ) / 2) ^ (l : ℕ) < (1 / 2) ^ (k : ℕ) := fun k l h =>
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
  refine ⟨fun k => ?_, fun k l h => ?_, fun k => ?_, fun k l h => ?_⟩
  · have h0 : (0 : ℝ) < (1 / 2) ^ (k : ℕ) := by positivity
    have h1 : ((1 : ℝ) / 2) ^ (k : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> simp only [rowPlace, pow_succ] <;> linarith
  · simp only [rowPlace, pow_succ]
    linarith [hpow k l h]
  · have h0 : (0 : ℝ) < (1 / 2) ^ (k : ℕ) := by positivity
    have h1 : ((1 : ℝ) / 2) ^ (k : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> simp only [layerPlace] <;> linarith
  · simp only [layerPlace]
    linarith [hpow k l h]

end Skein.SLnCounit

end

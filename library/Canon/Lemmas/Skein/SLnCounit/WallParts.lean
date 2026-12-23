/-
Framed points in the lower half of the stacked cube, and the collars over a box at the wall.
-/
import Canon.Lemmas.Skein.SLnCounit.Column
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCounit.Resolved

/-!
# Figures in the column

A set of oriented framed points of the cube gives a figure of one colour in the lower half of the
stacked cube.  Over a box at the wall an end point of height `a` continues as a collar, which
stands over the end point, is led to a place `q` and then comes to the middle of the square; with
a place in the block it stays in the column.

## Main definitions

* `Skein.SLnCounit.lowFigure`: the figure of a set of framed points.
* `Skein.SLnCounit.collarCurve`, `Skein.SLnCounit.collarSet`: the collar over the box.

## Main results

* `Skein.SLnCounit.squeeze_collarCurve_mem`: the collar stays in the column.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open SLnSkein
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The figure of a set of framed points, in the colour of all strands, retracted to the lower
half of the cube. -/
def lowFigure (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Figure (VectorCat R n v) :=
  Figure.map (squeeze false) ((fun z => (z.1, z.2.1, z.2.2, colour v)) '' S, ∅)

/-- It has no coupons. -/
theorem lowFigure_snd (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    (lowFigure (R := R) (n := n) v S).2 = ∅ := by
  simp [lowFigure, Figure.map]

/-- Unions of framed points give unions of figures. -/
theorem lowFigure_union (S S' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    lowFigure (R := R) (n := n) v (S ∪ S') = lowFigure v S ⊔ lowFigure v S' :=
  Prod.ext (by simp [lowFigure, Figure.map, image_union])
    (by simp [lowFigure, Figure.map])

/-- The collar over the end point of height `a`, at a level: led to the place `q`. -/
def collarCurve (r a q z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * a * (1 - smoothStep (8 / 10) (9 / 10) z),
    (1 - smoothStep (6 / 10) (7 / 10) z) * (1 / 2 + r * a) + smoothStep (6 / 10) (7 / 10) z * q, z)

/-- The oriented framed points of the collar, directed upwards if `k`. -/
def collarSet (r a q : ℝ) (k : Bool) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  framedSet (Icc (1 / 2) 1) (collarCurve r a q) (fun z => outward k • deriv (collarCurve r a q) z)
    fun _ => (1, 0, 0)

/-- The collar is smooth. -/
theorem contDiff_collarCurve (r a q : ℝ) : ContDiff ℝ ∞ (collarCurve r a q) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)))).prodMk
    ((((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
      ((contDiff_smoothStep _ _).mul contDiff_const)).prodMk contDiff_id)

/-- **The collar stays in the column** when its place is in the block. -/
theorem squeeze_collarCurve_mem {r ρ a q z : ℝ} {Z : ℝ → ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (ha : |a| ≤ ρ)
    (hq : q ∈ Icc (1 / 2 : ℝ) (3 / 4)) (hz : z ∈ Icc (1 / 2 : ℝ) 1) :
    squeeze false (collarCurve r a q z) ∈ column r ρ Z '' Icc 0 1 := by
  have hw : (level false + z) / 2 = z / 2 := by simp [level]
  have hs : smoothStep (3 / 10) (35 / 100) (z / 2) = smoothStep (6 / 10) (7 / 10) z := by
    simp only [smoothStep]
    congr 1
    ring
  rw [mem_column_image_iff hr hr' hρ hZ]
  simp only [squeeze, collarCurve, hw]
  refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_, ?_⟩
  · have h8 := smoothStep_nonneg (8 / 10) (9 / 10) z
    have h8' := smoothStep_le_one (8 / 10) (9 / 10) z
    have hW : 2 * r * ρ ≤ columnWidth r ρ (z / 2) := by
      have h1 := smoothStep_nonneg (36 / 100) (39 / 100) (z / 2)
      simp only [columnWidth]
      nlinarith [mul_le_mul hr' hρ.2.le hρ.1.le (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hr,
      abs_of_nonneg (sub_nonneg.2 h8')]
    calc r * |a| * (1 - smoothStep (8 / 10) (9 / 10) z) ≤ r * |a| :=
          mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ r * ρ := mul_le_mul_of_nonneg_left ha hr.le
      _ ≤ columnWidth r ρ (z / 2) / 2 := by linarith
  · have h6 := smoothStep_nonneg (6 / 10) (7 / 10) z
    have h6' := smoothStep_le_one (6 / 10) (7 / 10) z
    have ha' : |r * a| ≤ r * (6 / 5) := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (ha.trans (by linarith [hρ.2])) hr.le
    obtain ⟨a1, a2⟩ := abs_le.1 ha'
    simp only [columnMid, columnDepth, columnShare, hs]
    rw [abs_le]
    constructor <;> nlinarith [hq.1, hq.2]

end Skein.SLnCounit

end

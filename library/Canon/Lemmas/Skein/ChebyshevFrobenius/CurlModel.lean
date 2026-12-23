/-
The two cells and the four strands of the curl of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.GlueStrip
import Canon.Lemmas.Skein.ChebyshevFrobenius.TriangularChart

/-!
# The two cells and the four strands of the curl of the corner model

In the corner model of the finger move (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) the
`0`-smoothing of the new crossing, `Skein.KCF.cornerSmoothing zeroSmoothing`, consists inside
the cube of two strands: one joins the western to the southern face around the new crossing,
the other joins the eastern to the northern face and makes one full turn on its way.  The
`∞`-smoothing of the standard crossing, `inftySmoothing`, consists of two bands around rounded
corners, one in the south-west and one in the north-east.  This file defines the four strands
as strips of the plane of the parameters, and the two cells of the cube in which the bands of
the `∞`-smoothing are carried to the strands of the `0`-smoothing of the corner model.

A cell is the triangular chart `Skein.KCF.triangularChart` over a plan `Skein.KCF.cornerPlan`
whose level curves are rounded corners: with `A` and `B` the coordinates of the plane along two
perpendicular directions `v` and `v'`, the point `cornerPlan v v' ε lam Ω P (X, Y)` lies on the
level `A + B - ε * smoothAbs ((B - A) / ε) = -2 * Ω Y`, at the place
`B - A = lam * X + turnStep (X / 2) * P Y`.

## Main definitions

* `Skein.KCF.cornerLevel`, `Skein.KCF.cornerSpread`, `Skein.KCF.cornerPlan`: the plan of a cell
  around a corner.
* `Skein.KCF.curlPlanOne`, `Skein.KCF.curlPlanTwo`, `Skein.KCF.curlHeight`: the plans and the
  height of the two cells.
* `Skein.KCF.cornerClock`: the change of clock of a strand of a cell.
* `Skein.KCF.curlArcOne`, `Skein.KCF.curlArcTwo`: the two bands of the `∞`-smoothing.
* `Skein.KCF.cornerZeroOne`, `Skein.KCF.cornerZeroTwo`: the two strands of the `0`-smoothing of
  the corner model, and `Skein.KCF.curlStrandOne`, `Skein.KCF.curlStrandTwo`: the same strands
  with the clocks of the cells.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The plan of a cell around a corner -/

/-- A function of the line with three slopes: the identity on `[-a', a]`, the slope `m` above
`b` and the slope `m'` below `-b'`. -/
def cornerLevel (a b m a' b' m' Y : ℝ) : ℝ :=
  Y - (1 - m) * step a b Y * (Y - b) - (1 - m') * step a' b' (-Y) * (Y + b')

/-- The spread of the levels of a cell around a corner: `p₀ + Ω Y` above `-3`; below, the slope
`m'` of `Ω` is taken off, so that the spread stays positive. -/
def cornerSpread (p₀ m' : ℝ) (Ω : ℝ → ℝ) (Y : ℝ) : ℝ :=
  p₀ + Ω Y + m' * step 3 (301 / 100) (-Y) * (-Y - 3)

/-- The plan of a cell around a corner.  With `A` and `B` the coordinates of the plane along
the directions `v` and `v'`, the point `cornerPlan v v' ε lam Ω P (X, Y)` lies on the rounded
corner `A + B - ε * smoothAbs ((B - A) / ε) = -2 * Ω Y`, at the place
`B - A = lam * X + turnStep (X / 2) * P Y`. -/
def cornerPlan (v v' : ℝ × ℝ) (ε lam : ℝ) (Ω P : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let u := lam * q.1 + turnStep (q.1 / 2) * P q.2
  let A := (ε * smoothAbs (u / ε) - 2 * Ω q.2 - u) / 2
  let B := (ε * smoothAbs (u / ε) - 2 * Ω q.2 + u) / 2
  (A * v.1 + B * v'.1, A * v.2 + B * v'.2)

/-- The levels of the first cell, around the south-western corner. -/
def curlLevelOne : ℝ → ℝ :=
  cornerLevel (13 / 50) (27 / 100) (1 / 1000) (13 / 50) (27 / 100) (15 / 16)

/-- The levels of the second cell, around the north-eastern corner: the last one passes through
the ball of the new crossing, between the two strands of its `0`-smoothing. -/
def curlLevelTwo : ℝ → ℝ :=
  cornerLevel (13 / 50) (17 / 16) (9 / 10) (13 / 50) (9 / 25) (1 / 6)

/-- The plan of the first cell: around the south-western corner, from the western to the
southern face of the cube. -/
def curlPlanOne : ℝ × ℝ → ℝ × ℝ :=
  cornerPlan (axis 2) (axis 3) (1 / 20) (1 / 20) curlLevelOne
    (cornerSpread (57 / 20) (15 / 16) curlLevelOne)

/-- The plan of the second cell: around the north-eastern corner, from the eastern to the
northern face of the cube. -/
def curlPlanTwo : ℝ × ℝ → ℝ × ℝ :=
  cornerPlan (axis 0) (axis 1) (1 / 80) (1 / 20) curlLevelTwo
    (cornerSpread (57 / 20) (1 / 6) curlLevelTwo)

/-- The height of the two cells: they are the slab `|z| ≤ 1/10` over their plans. -/
def curlHeight (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 2 / 30

/-! ### The strands -/

/-- The change of clock of a strand of a cell: an increasing function with the slope `lam` for
`2 ≤ |t|` and the values `-ρ` and `ρ` at `-3` and `3`. -/
def cornerClock (lam ρ t : ℝ) : ℝ := lam * t + turnStep (t / 2) * (ρ - 3 * lam)

/-- The south-western band of the `∞`-smoothing, from the western to the southern face of the
cube, with the clock of the first cell. -/
def curlArcOne (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  smoothingStrip (axis 2) (axis 3) (cornerClock (1 / 20) (11 / 4) q.1, q.2)

/-- The north-eastern band of the `∞`-smoothing, from the eastern to the northern face of the
cube, with the clock of the second cell. -/
def curlArcTwo (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  smoothingStrip (axis 0) (axis 1) (cornerClock (1 / 20) (11 / 4) q.1, q.2)

/-- The three pieces of the first strand of the `0`-smoothing of the corner model, with the
clock of the second one: the western arm and the finger down to its bottom, the corner in the
chart of the new crossing, and the sag from its bottom back to the southern arm. -/
def cornerZeroOnePiece : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  | 0 => fun q => cornerFinger ((q.1 - 1 / 4) / 4, q.2)
  | 1 => cornerArc 1 2
  | _ => fun q => cornerSag (-(q.1 + 1 / 4) / 4, -q.2)

/-- **The first strand of the `0`-smoothing of the corner model**, from the western to the
southern face of the cube: the glue of its three pieces, with steps on `[-4, -3]` and
`[3, 4]`. -/
def cornerZeroOne : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  glueSeq (fun j => [(-4 : ℝ), 3].getD j 0) (fun j => [(-3 : ℝ), 4].getD j 0)
    cornerZeroOnePiece 2

/-- The five pieces of the second strand of the `0`-smoothing of the corner model, with the
clock of the third one: the eastern arm and the corner of the flat cross down to the southern
arm, the sag down to its bottom, the corner in the chart of the new crossing, the finger from
its bottom back to the western arm, and the corner of the flat cross up to the northern arm. -/
def cornerZeroTwoPiece : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  | 0 => fun q => smoothingStrip (axis 0) (axis 3) ((q.1 + 815 / 4) / 80, q.2)
  | 1 => fun q => cornerSag ((1 / 4 - q.1) / 4, -q.2)
  | 2 => cornerArc 0 3
  | 3 => fun q => cornerFinger ((q.1 + 1 / 4) / 4, q.2)
  | _ => fun q => smoothingStrip (axis 2) (axis 1) ((q.1 - 815 / 4) / 80, q.2)

/-- **The second strand of the `0`-smoothing of the corner model**, from the eastern to the
northern face of the cube, with one full turn around the new crossing: the glue of its five
pieces, with steps on `[-60, -20]`, `[-4, -3]`, `[3, 4]` and `[20, 60]`. -/
def cornerZeroTwo : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  glueSeq (fun j => [(-60 : ℝ), -4, 3, 20].getD j 0) (fun j => [(-20 : ℝ), -3, 4, 60].getD j 0)
    cornerZeroTwoPiece 4

/-- The first strand of the `0`-smoothing of the corner model, with the clock of the first
cell. -/
def curlStrandOne (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cornerZeroOne (cornerClock 4 (63 / 4) q.1, q.2)

/-- The second strand of the `0`-smoothing of the corner model, with the clock of the second
cell. -/
def curlStrandTwo (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cornerZeroTwo (cornerClock 4 (1695 / 4) q.1, q.2)

end Skein.KCF

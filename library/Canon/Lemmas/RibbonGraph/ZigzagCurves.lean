/-
The curves of the zigzag of a cap and a cup over an object of the category of ribbon diagrams
over the square, and the family of curves that straightens it (Cooke, Excision of skein
categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The curves of a zigzag

The zigzag identities of the duals of the category of ribbon diagrams over the square say that
a cap over an object beside the vertical ribbons over it, followed by the vertical ribbons
beside a cup, is isotopic to a slide of the vertical ribbons. In standard position the square
is cut into three strips in the second coordinate: a ribbon rises in the third strip, turns in
the cup into the second strip, where it descends, turns in the cap into the first strip and
rises again (or the same from the first strip to the third, for the second identity).

This file defines the curve of such a ribbon and a family of curves, parametrised by a time
`u`, that joins the straight slide (`u = 0`) to the zigzag (`u = 1`) in four steps: the ribbon
is pushed sideways into its own plane and bent, it is folded in height, the fold is squeezed
into the two arcs, and the sideways push is confined to the arcs.

## Main definitions

* `RibbonGraphB.Block.lThird`, `RibbonGraphB.Block.mThird`, `RibbonGraphB.Block.rThird`,
  `RibbonGraphB.Block.lTwoThirds`, `RibbonGraphB.Block.rTwoThirds`: the strips.
* `RibbonGraphB.zigStrand`, `RibbonGraphB.zigFrame`: the curve of a ribbon of the zigzag and its
  framing.
* `RibbonGraphB.zigCurve`, `RibbonGraphB.zigFraming`: the family of curves and framings.
-/

open Set

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The retraction of the square onto its strip `y < 1 / 3`. -/
def lThird : Block :=
  rect 0 1 0 (1 / 3)

/-- The retraction of the square onto its strip `1 / 3 < y < 2 / 3`. -/
def mThird : Block :=
  rect 0 1 (1 / 3) (1 / 3)

/-- The retraction of the square onto its strip `2 / 3 < y`. -/
def rThird : Block :=
  rect 0 1 (2 / 3) (1 / 3)

/-- The retraction of the square onto its strip `y < 2 / 3`. -/
def lTwoThirds : Block :=
  rect 0 1 0 (2 / 3)

/-- The retraction of the square onto its strip `1 / 3 < y`. -/
def rTwoThirds : Block :=
  rect 0 1 (1 / 3) (2 / 3)

end Block

/-- The height of a ribbon of the zigzag, as a function of its parameter `r`: it rises with
speed `2` from `0` to `3 / 4`, reached at `r = 3 / 8`, descends to `1 / 4`, reached at
`r = 5 / 8`, and rises to `1`. The two turns are the turns of an arc, between the parameters
`1 / 4` and `1 / 2` and between `1 / 2` and `3 / 4`. -/
def zigHeight (r : ℝ) : ℝ :=
  2 * r - (4 * r - 3 / 2) * smoothStep (1 / 3) (2 / 3) (4 * r - 1) +
    (4 * r - 5 / 2) * smoothStep (1 / 3) (2 / 3) (4 * r - 2)

/-- The sideways position of a ribbon of the zigzag, as a function of its parameter `r`: it
steps from `2 / 3` to `1 / 3` while the ribbon crosses in the first arc, and from `1 / 3` to `0`
while it crosses in the second arc. -/
def zigSlide (r : ℝ) : ℝ :=
  (2 - smoothStep (1 / 3) (2 / 3) (4 * r - 1) - smoothStep (1 / 3) (2 / 3) (4 * r - 2)) / 3

/-- The curve of the ribbon of the zigzag over the point `p = (x, y)`, in its parameter `r`:
the ribbon rises over `(x, (2 + y) / 3)` from the bottom to the height `1 / 2`, runs through a
cup pushed by `c'` to come down over `(x, (1 + y) / 3)`, runs through a cap pushed by `c` to
come up over `(x, y / 3)`, and rises to the top. With `mir = true` it is reflected in the
second coordinate: it runs from `(x, y / 3)` through `(x, (1 + y) / 3)` to `(x, (2 + y) / 3)`. -/
def zigStrand (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + p.2 * (c' * arcBump (4 * r - 1) + c * arcBump (4 * r - 2)),
    p.2 / 3 + (if mir then 2 / 3 - zigSlide r else zigSlide r), zigHeight r)

/-- The framing vector of the ribbon of the zigzag of a point framed by `v`, at the parameter
`r`: the vector `(v.1, v.2 / 3)` on the vertical parts, turned to the first coordinate direction
or its opposite, the one on its side, in the middle of the two arcs. -/
def zigFrame (v : ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - (arcBump (4 * r - 1) + arcBump (4 * r - 2))) * v.1 +
      (arcBump (4 * r - 1) + arcBump (4 * r - 2)) * (if 0 ≤ v.1 then 1 else -1),
    (1 - (arcBump (4 * r - 1) + arcBump (4 * r - 2))) * (v.2 / 3), 0)

/-- The change of parameter of the zigzag: a smooth increasing function of `τ` that is `τ / 2`
up to `1 / 3` and `(1 + τ) / 2` from `2 / 3` on, so that a ribbon of the zigzag, which leaves
the bottom and reaches the top with speed `2` in its own parameter, does so with speed `1`. -/
def zigParam (τ : ℝ) : ℝ :=
  (τ + smoothStep (1 / 3) (2 / 3) τ) / 2

/-- The profile of the middle part of a ribbon of the zigzag: `0` near the two ends and `1` for
the parameters between `1 / 12` and `11 / 12`. -/
def zigMid (r : ℝ) : ℝ :=
  smoothStep (1 / 24) (1 / 12) r - smoothStep (11 / 12) (23 / 24) r

/-- The sideways position of a tilted ribbon: it decreases from `2 / 3`, up to the parameter
`1 / 4`, to `0`, from the parameter `3 / 4` on. -/
def zigTilt (r : ℝ) : ℝ :=
  2 / 3 * (1 - smoothStep (1 / 4) (3 / 4) r)

/-- A step of the straightening of the zigzag, as a function of the time `u`: it runs from `0`
to `1` while `u` runs from `a` to `a + 1 / 4`. The four steps are the ones with `a = 0`,
`1 / 4`, `1 / 2` and `3 / 4`. -/
def zigStep (a u : ℝ) : ℝ :=
  smoothStep a (a + 1 / 4) u

/-- The sideways push of a ribbon during the straightening of the zigzag, by which its second
coordinate is multiplied: in the first step a push by `c` grows on the middle part of the
ribbon, and in the last step it is confined to the two arcs, where it becomes the push by `c'`
of the cup and the push by `c` of the cap. -/
def zigPush (c c' u τ : ℝ) : ℝ :=
  zigStep 0 u * ((1 - zigStep (3 / 4) u) * (c * zigMid (zigParam τ)) +
    zigStep (3 / 4) u * (c' * arcBump (4 * zigParam τ - 1) + c * arcBump (4 * zigParam τ - 2)))

/-- The turn of the framing of a ribbon during the straightening of the zigzag, between `0`,
where the framing is that of the point, and `1`, where it is the first coordinate direction or
its opposite. -/
def zigTurn (u τ : ℝ) : ℝ :=
  zigStep 0 u * ((1 - zigStep (3 / 4) u) * zigMid (zigParam τ) +
    zigStep (3 / 4) u * (arcBump (4 * zigParam τ - 1) + arcBump (4 * zigParam τ - 2)))

/-- The sideways position of a ribbon during the straightening of the zigzag: the straight
slide from `2 / 3` to `0` at the time `0`, tilted in the first step, and squeezed into the two
steps of the zigzag in the third step. -/
def zigSide (u τ : ℝ) : ℝ :=
  (1 - zigStep 0 u) * (2 / 3 * (1 - smoothStep (1 / 3) (2 / 3) τ)) +
    zigStep 0 u * ((1 - zigStep (1 / 2) u) * zigTilt (zigParam τ) +
      zigStep (1 / 2) u * zigSlide (zigParam τ))

/-- The height of a ribbon during the straightening of the zigzag: the parameter itself up to
the second step, in which it is folded into the height of the zigzag. -/
def zigLift (u τ : ℝ) : ℝ :=
  (1 - zigStep (1 / 4) u) * τ + zigStep (1 / 4) u * zigHeight (zigParam τ)

/-- The curve, at the time `u`, of the ribbon over the point `p = (x, y)` in the straightening
of the zigzag of a cap pushed by `c` and a cup pushed by `c'`: at the time `0` the vertical
ribbon that slides straight from `(x, (2 + y) / 3)` to `(x, y / 3)`, at the time `1` the ribbon
of the zigzag, in the parameter changed by `zigParam`. With `mir = true` everything is
reflected in the second coordinate within the strip of the ribbon. -/
def zigCurve (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (u τ : ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + p.2 * zigPush c c' u τ,
    p.2 / 3 + (if mir then 2 / 3 - zigSide u τ else zigSide u τ), zigLift u τ)

/-- The framing, at the time `u`, of the ribbon of a point framed by `v` in the straightening
of the zigzag: the vector `(v.1, v.2 / 3)` turned towards the first coordinate direction or its
opposite, the one on its side, by the amount `zigTurn`. -/
def zigFraming (v : ℝ × ℝ) (u τ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - zigTurn u τ) * v.1 + zigTurn u τ * (if 0 ≤ v.1 then 1 else -1),
    (1 - zigTurn u τ) * (v.2 / 3), 0)

end RibbonGraphB

end

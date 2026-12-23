/-
The collar of a germ of tangles of the bigon and its tangle in a box.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.BigonRightWord
import Canon.Lemmas.Skein.Biangle.ClassValue
import Canon.Lemmas.Tangle.Ribbon.StackingTangles

/-!
# The collar of a germ of tangles of the bigon and its tangle in a box

A germ of a tangle of the thickened strip `[0, 1] × ℝ × ℝ` is moved, by an explicit family of
germs, to a germ which is straight near the two walls: the strip is widened on both sides and
every end is pulled out to the new wall along a segment orthogonal to the wall
(`Skein.Bigon.collarArc`).  A germ which is straight near the walls is sent by the map
`Skein.Bigon.boxMap` to a framed tangle in a box, the left wall going to the bottom face and the
right wall to the top face; the ends on a wall are put on the line of the face in the order of
their heights.  The biangle invariant of the class of this framed tangle is the value
`Skein.Bigon.boxValue`.

## Main definitions

* `Skein.Bigon.collarParam`, `Skein.Bigon.collarShift`, `Skein.Bigon.collarArc`,
  `Skein.Bigon.collarClosed`: the collar of a germ, at the time `θ`, with the width `δ`.
* `Skein.Bigon.IsStraightEnded c a`: the germ is straight near the walls.
* `Skein.Bigon.boxMap`, `Skein.Bigon.boxFrame`, `Skein.Bigon.IsBoxModel c a B`: the framed tangle
  `B` in the box is the image of the germ `(c, a)`.
* `Skein.Bigon.leftEnds`, `Skein.Bigon.leftWord`: the word of the states on the left edge.
* `Skein.Bigon.boxValue w b B s t`: the biangle invariant of the class of `B`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### The collar of a germ -/

/-- A smooth step from `0` on `(-∞, 1/8]` to `1` on `[7/8, ∞)`. -/
def collarStep (t : ℝ) : ℝ :=
  Real.smoothTransition ((8 * t - 1) / 6)

/-- A smooth step from `0` on `(-∞, 1/4]` to `1` on `[3/4, ∞)`. -/
def collarCore (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1 / 2)

/-- The change of the parameter of an arc in the collar of width `δ` at the time `θ`.  For
`θ ≤ 1/2` it goes from the identity to the map `t ↦ δ t + (1 - δ) collarCore t`, which carries
`[0, 1/4]` into `[0, δ]`; for `θ ≥ 1/2` it goes on to the map
`t ↦ δ collarStep t + (1 - δ) collarCore t`, which is constant on `[0, 1/8]` and on
`[7/8, 1]`. -/
def collarParam (δ θ t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * θ)) * t + Real.smoothTransition (2 * θ) *
    (δ * ((1 - Real.smoothTransition (2 * θ - 1)) * t +
      Real.smoothTransition (2 * θ - 1) * collarStep t) + (1 - δ) * collarCore t)

/-- The profile of the shift of an end: `1 - 4 t` on `(-∞, 1/8]`, decreasing to `0` on
`[1/8, 1/4]`, and `0` on `[1/4, ∞)`. -/
def collarShift (t : ℝ) : ℝ :=
  (1 - 4 * t) * (1 - Real.smoothTransition (8 * t - 1))

/-- The affine map which carries `[-θ, 1 + θ]` onto `[0, 1]`. -/
def squeeze (θ x : ℝ) : ℝ :=
  (x + θ) / (1 + 2 * θ)

/-- The collar of an arc `a` of a germ of a tangle of the strip, of width `δ`, at the time `θ`.
With `ϑ = smoothTransition (2 θ - 1)`: the strip is widened by `ϑ` on both sides, each end of
the arc is pulled out to the new wall by the shift `ϑ * collarShift` in the direction orthogonal
to the wall, the parameter is changed by `collarParam δ θ`, and the widened strip is squeezed
back onto the strip.  At the time `0` this is the arc `a`; at the time `1` the arc is straight
near the walls. -/
def collarArc (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun p =>
  ((projIcc 0 1 zero_le_one (squeeze (Real.smoothTransition (2 * θ - 1))
      (((a (collarParam δ θ p.1, p.2)).1.1 : ℝ) - Real.smoothTransition (2 * θ - 1) *
        (collarShift p.1 * (1 - 2 * ((a (0, 0)).1.1 : ℝ)) +
          collarShift (1 - p.1) * (1 - 2 * ((a (1, 0)).1.1 : ℝ))))),
    (a (collarParam δ θ p.1, p.2)).1.2), (a (collarParam δ θ p.1, p.2)).2)

/-- The collar of a closed component `c` of a germ of a tangle of the strip at the time `θ`: the
component in the widened strip, squeezed back onto the strip. -/
def collarClosed (θ : ℝ) (c : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun p =>
  ((projIcc 0 1 zero_le_one (squeeze (Real.smoothTransition (2 * θ - 1)) ((c p).1.1 : ℝ)),
    (c p).1.2), (c p).2)

/-- The germ `(c, a)` of a tangle of the strip is *straight near the walls*: the cores meet the
two collars `x ≤ 1/6` and `x ≥ 5/6` only along the arcs at the parameters `t ≤ 1/8` and
`t ≥ 7/8`, and there the arc runs on the segment orthogonal to the wall through its end, with
the speed `4/3`, while its transversals are the vertical lines, with the heights of the
transversal of the end. -/
def IsStraightEnded {n m : ℕ} (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop :=
  (∀ i s, ((c i (s, 0)).1.1 : ℝ) ∈ Ioo (1 / 6 : ℝ) (5 / 6)) ∧
  ∀ j, (∀ t ∈ Ioo (1 / 8 : ℝ) (7 / 8), ((a j (t, 0)).1.1 : ℝ) ∈ Ioo (1 / 6 : ℝ) (5 / 6)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s,
      ((a j (t, s)).1.1 : ℝ) =
        ((a j (0, 0)).1.1 : ℝ) + (1 - 2 * ((a j (0, 0)).1.1 : ℝ)) * (4 * t / 3) ∧
      (a j (t, s)).1.2 = (a j (0, 0)).1.2 ∧ (a j (t, s)).2 = (a j (0, s)).2) ∧
    ∀ t ∈ Icc (7 / 8 : ℝ) 1, ∀ s,
      ((a j (t, s)).1.1 : ℝ) =
        ((a j (1, 0)).1.1 : ℝ) + (1 - 2 * ((a j (1, 0)).1.1 : ℝ)) * (4 * (1 - t) / 3) ∧
      (a j (t, s)).1.2 = (a j (1, 0)).1.2 ∧ (a j (t, s)).2 = (a j (1, s)).2

/-! ### The tangle in the box -/

/-- An increasing diffeomorphism of the line onto `(-1, 1)`. -/
def boxTanh (z : ℝ) : ℝ :=
  z / Real.sqrt (1 + z ^ 2)

/-- An increasing diffeomorphism of the line onto `(0, 1)`. -/
def boxSigmoid (y : ℝ) : ℝ :=
  (1 + boxTanh y) / 2

/-- A smooth function on the line which is `1` on `(-∞, 1/18]` and on `[17/18, ∞)` and `0` on
`[1/9, 8/9]`. -/
def boxCut (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (18 * x - 1) + Real.smoothTransition (18 * x - 16)

/-- The diffeomorphism of the thickened strip onto the box `(0, 1) × (-1, 1) × [0, 1]`, which
sends the direction of the walls to the first coordinate, the heights to the second coordinate,
reversed, and the direction across the strip to the third coordinate. -/
def boxStd (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (boxSigmoid p.1.2, -boxTanh p.2, (p.1.1 : ℝ))

/-- The map of the thickened strip to the box `(0, 1) × (-1, 1) × [0, 1]` which is `boxStd` over
`1/9 ≤ x ≤ 8/9` and sends the point of height `z` of a wall to the point `(boxSigmoid z, 0)` of
the corresponding face; in between the two are interpolated. -/
def boxMap (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - boxCut p.1.1) * boxSigmoid p.1.2 + boxCut p.1.1 * boxSigmoid p.2,
    -((1 - boxCut p.1.1) * boxTanh p.2), (p.1.1 : ℝ))

/-- The framing vector in the box at the parameter `t` of a component `a` of a germ: the image
under `boxStd` of the transversal vector, interpolated near the walls with the vector
`(0, -1, 0)`. -/
def boxFrame (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 - boxCut (a (t, 0)).1.1) • deriv (fun s => boxStd (a (t, s))) 0 +
    boxCut (a (t, 0)).1.1 • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- The framed tangle `B` in the box of width `1` and height `1` is the image of the germ
`(c, a)` of a tangle of the strip: its arcs and closed components are the images of the cores
under `boxMap`, and its framing is `boxFrame`. -/
def IsBoxModel {n m : ℕ} (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (B : FramedTangleB m n) : Prop :=
  B.width = 1 ∧ B.height = 1 ∧
  (∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    B.arc j t = boxMap (a j (t, 0)) ∧ B.arcFrame j t = boxFrame (a j) t) ∧
  ∀ i t, B.circle i t = boxMap (c i (t, 0)) ∧ B.circleFrame i t = boxFrame (c i) t

/-! ### The states on the left edge and the value -/

/-- The ends on the left edge `x = 0` of the arcs `a`, listed in increasing order of height. -/
def leftEnds {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : List (Fin m × Bool) :=
  open Classical in
  ((List.finRange m ×ˢ [false, true]).filter fun e =>
      decide (((a e.1 (cond e.2 1 0, 0)).1.1 : ℝ) = 0)).mergeSort
    fun e e' => decide ((a e.1 (cond e.2 1 0, 0)).2 ≤ (a e'.1 (cond e'.2 1 0, 0)).2)

/-- The word of the states on the left edge, read upwards. -/
def leftWord {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ) :
    List ℤˣ :=
  (leftEnds a).map fun e => σ e.1 e.2

variable {R : Type*} [CommRing R]

/-- The biangle invariant of the class of the framed tangle `B` in a box, for the states `s` on
the bottom line and `t` on the top line, read from left to right. -/
def boxValue (w : Rˣ) (b : Bool) {a c : ℕ} (B : FramedTangleB a c) (s t : List ℤˣ) : R :=
  Biangle.classEval TangleB.FramedHom.stacking w b
    (TangleB.FramedHom.mk B ⟨rfl, rfl⟩) s t

end Bigon

end Skein

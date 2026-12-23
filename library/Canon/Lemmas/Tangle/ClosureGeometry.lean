/-
Closing up a tangle whose end points lie on the bottom face of its box: the geometric notions.
-/
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closing a tangle with all end points on the bottom face

The closure functionals on the bracket of a tangle diagram come from links: a tangle whose end
points all lie on the bottom face, at the places `1, …, 2 N`, is changed near the bottom face by
half twists that exchange two neighbouring end points, and is then closed up by small arcs below
the box that join the places `2 j + 1` and `2 j + 2`.  This file fixes the notions; the
constructions and their diagrams are in the files that import it.

## Main definitions

* `TangleB.IsBottomCollared`: all end points lie on the bottom face at the places `1, …, 2 N`, and
  below the height `ζ` the tangle consists of vertical segments over them.
* `TangleB.twistMap`: the half twist of space about a vertical axis, between the heights `ζ / 2` and
  `ζ`; `TangleB.IsTwistOf`: a tangle is the image of another one under such a half twist.
* `TangleB.IsSorted`: every arc joins the places `2 j + 1` and `2 j + 2` for some `j`.
* `TangleB.IsCupClosure`: a link consists of the arcs of a tangle, closed up below the box, and of
  its closed components.
* `TangleB.RawPD.bendEquiv`: the renaming of the end points of a diagram code when the top line is
  bent down to the right of the bottom line.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {N l : ℕ}

/-- The tangle `T` has all its end points on the bottom face, at the places `1, …, 2 N` of the
line `y = 0`, in a box of width at least `2 N + 1`, and is collared there: the points below the
height `ζ` belong to the pieces of the arcs with parameters within `η` of the ends, these pieces
run on the vertical lines through the end points as long as they are below the height `ζ`, and
there the height increases at the start of an arc and decreases at its end. -/
def IsBottomCollared (T : TangleB N l) (η ζ : ℝ) : Prop :=
  0 < η ∧ η < 1 / 2 ∧ 0 < ζ ∧ (2 * N : ℝ) + 1 ≤ T.width ∧
  (∀ i, ∃ p q : ℕ, p < 2 * N ∧ q < 2 * N ∧
    T.arc i 0 = ((p : ℝ) + 1, 0, 0) ∧ T.arc i 1 = ((q : ℝ) + 1, 0, 0)) ∧
  (∀ i, ∀ t ∈ Icc η (1 - η), ζ ≤ (T.arc i t).2.2) ∧
  (∀ j t, ζ ≤ (T.circle j t).2.2) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) η, (T.arc i t).2.2 ≤ ζ →
    (T.arc i t).1 = (T.arc i 0).1 ∧ (T.arc i t).2.1 = 0 ∧ 0 < (deriv (T.arc i) t).2.2) ∧
  ∀ i, ∀ t ∈ Icc (1 - η) (1 : ℝ), (T.arc i t).2.2 ≤ ζ →
    (T.arc i t).1 = (T.arc i 1).1 ∧ (T.arc i t).2.1 = 0 ∧ (deriv (T.arc i) t).2.2 < 0

/-- Every arc of the tangle joins the places `2 j + 1` and `2 j + 2` of the bottom line for some
`j`, in one of the two directions. -/
def IsSorted (T : TangleB N l) : Prop :=
  ∀ i : Fin N, ∃ j : ℕ,
    ((T.arc i 0).1 = 2 * (j : ℝ) + 1 ∧ (T.arc i 1).1 = 2 * (j : ℝ) + 2) ∨
      ((T.arc i 0).1 = 2 * (j : ℝ) + 2 ∧ (T.arc i 1).1 = 2 * (j : ℝ) + 1)

/-- The share of the half twist that is made at the height `z`: all of it below the height
`ζ / 2`, nothing above the height `ζ`, and one half exactly at the height `3 ζ / 4`. -/
noncomputable def twistProfile (ζ z : ℝ) : ℝ :=
  1 - Curve.smoothStep (2 * z / (3 * ζ))

/-- The share of the half twist that is made at the squared distance `r` from the axis: all of it
up to the distance `3 / 5`, nothing from the distance `4 / 5` on. -/
noncomputable def twistRadial (r : ℝ) : ℝ :=
  Real.smoothTransition ((16 - 25 * r) / 7)

/-- The angle by which the half twist about the vertical axis through `(c, 0)` turns the
horizontal plane through the point `p`; the sign `s` is `1` or `-1`. -/
noncomputable def twistAngle (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  s * Real.pi * twistProfile ζ p.2.2 * twistRadial ((p.1 - c) ^ 2 + p.2.1 ^ 2)

/-- The half twist of space about the vertical axis through the point `(c, 0)` of the plane
`z = 0`: every horizontal plane is turned about the axis, by the angle `s π` below the height
`ζ / 2` and not at all above the height `ζ`, and only within the distance `4 / 5` of the axis.
The two vertical lines at the distance `1 / 2` from the axis in the plane `y = 0` are exchanged
below the height `ζ / 2`; for `s = 1` the line that starts on the left passes in front. -/
noncomputable def twistMap (c ζ s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (c + (p.1 - c) * Real.cos (twistAngle c ζ s p) - p.2.1 * Real.sin (twistAngle c ζ s p),
    (p.1 - c) * Real.sin (twistAngle c ζ s p) + p.2.1 * Real.cos (twistAngle c ζ s p), p.2.2)

/-- The tangle `T'` is the image of `T` under the half twist that exchanges the end points at
the places `k + 1` and `k + 2`, between the heights `ζ / 2` and `ζ`; the strand that comes down
to the place `k + 2` passes in front if `front` is true, and behind otherwise. -/
def IsTwistOf (T' T : TangleB N l) (ζ : ℝ) (k : ℕ) (front : Bool) : Prop :=
  T'.width = T.width ∧ T'.height = T.height ∧
  (∀ i t, T'.arc i t = twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.arc i t)) ∧
  ∀ j t, T'.circle j t = twistMap ((k : ℝ) + 3 / 2) ζ (if front then 1 else -1) (T.circle j t)

/-- The point of Euclidean space with the coordinates `(x, z, -y)` of a point `(x, y, z)` of the
box of a tangle: the plane of the diagram becomes the horizontal plane, and what is in front in
the box lies above. -/
noncomputable def toDiagramSpace (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2.2, -p.2.1]

/-- The link `L` is a closure of the tangle `T`, all of whose end points lie on the bottom face:
its first `N` components run along the arcs of `T`, the arc `i` during the times `0` to `π`, at
least above the height `ζ / 2`, and stay in the plane `y = 0` below that height; the other
components are the closed components of `T`. -/
def IsCupClosure (T : TangleB N l) (ζ : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l)) : Prop :=
  (∀ i : Fin N, ∀ t ∈ Icc (0 : ℝ) 1, ζ / 2 ≤ (T.arc i t).2.2 →
    L (Fin.castAdd l i) (Real.pi * t) = toDiagramSpace (T.arc i t)) ∧
  (∀ i : Fin N, ∀ s ∈ Ico (0 : ℝ) (2 * Real.pi), ζ / 2 ≤ L (Fin.castAdd l i) s 1 →
    s ≤ Real.pi ∧ L (Fin.castAdd l i) s = toDiagramSpace (T.arc i (s / Real.pi))) ∧
  (∀ i : Fin N, ∀ s, L (Fin.castAdd l i) s 1 < ζ / 2 → L (Fin.castAdd l i) s 2 = 0) ∧
  ∀ j : Fin l, ∀ s, L (Fin.natAdd N j) s = toDiagramSpace (T.circle j (s / (2 * Real.pi)))

namespace RawPD

/-- The renaming of the end points of a diagram code when the strip is bent so that the top line
comes to lie on the bottom line, to the right of the bottom end points and in the reverse order:
the bottom end point `i` keeps its place, and the top end point `j` becomes the bottom end point
`a + (b - 1 - j)`.  The number `c` of end points of the new diagram is `a + b`. -/
def bendEquiv (a b : ℕ) {c : ℕ} (h : a + b = c) : Fin a ⊕ Fin b ≃ Fin c ⊕ Fin 0 :=
  (((Equiv.sumCongr (Equiv.refl (Fin a)) Fin.revPerm).trans finSumFinEquiv).trans
    (finCongr h)).trans (Equiv.sumEmpty (Fin c) (Fin 0)).symm

@[simp]
theorem bendEquiv_inl (a b : ℕ) {c : ℕ} (h : a + b = c) (i : Fin a) :
    bendEquiv a b h (Sum.inl i) = Sum.inl (Fin.cast h (Fin.castAdd b i)) := rfl

@[simp]
theorem bendEquiv_inr (a b : ℕ) {c : ℕ} (h : a + b = c) (j : Fin b) :
    bendEquiv a b h (Sum.inr j) = Sum.inl (Fin.cast h (Fin.natAdd a j.rev)) := rfl

end RawPD

end TangleB

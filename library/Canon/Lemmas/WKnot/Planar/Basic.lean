/-
Diagrams of long virtual knots drawn in the plane.
-/
import Canon.WKnot.FramedLongWKnot

/-!
# Planar diagrams of long virtual knots

A diagram of a long virtual knot is an arc in the plane that runs from the bottom to the top, with
finitely many double points, each of them a real or a virtual crossing.  In general position with
respect to the height it is a list of slices, read upwards, each of which holds one minimum, one
maximum or one crossing.

## Main definitions

* `WKnot.PlanarSlice`: the slices.
* `WKnot.PlanarDiagram`: diagrams of long virtual knots in the plane.
* `WKnot.PlanarSlice.IsotopyMove`, `WKnot.PlanarSlice.VirtualMove`, `WKnot.PlanarSlice.RealMove`,
  `WKnot.PlanarSlice.OverMove`: the moves of such diagrams.
* `WKnot.PlanarDiagram.HasGaussDiagram`: the Gauss diagram that one reads along the arc.
-/

namespace WKnot

/-- A slice of a diagram in the plane, with `p` strands on its left: a minimum, a maximum, or a
crossing of two strands.  A crossing is virtual (`none`) or real.  At a real crossing the strand
that runs from the bottom left to the top right passes over the other one (`some true`) or under it
(`some false`). -/
inductive PlanarSlice
  | min (p : ℕ)
  | max (p : ℕ)
  | cross (p : ℕ) (x : Option Bool)
  deriving DecidableEq

namespace PlanarSlice

/-- The number of strands on the left of a slice. -/
def pos : PlanarSlice → ℕ
  | min p => p
  | max p => p
  | cross p _ => p

/-- The slice with `q` strands on its left. -/
def setPos (q : ℕ) : PlanarSlice → PlanarSlice
  | min _ => min q
  | max _ => max q
  | cross _ x => cross q x

/-- The number of strands that enter a slice from below. -/
def inp : PlanarSlice → ℕ
  | min _ => 0
  | _ => 2

/-- The number of strands that leave a slice upwards. -/
def out : PlanarSlice → ℕ
  | max _ => 0
  | _ => 2

/-- The slices of `w`, read upwards, fit one above the other, from `a` strands to `b` strands. -/
def Fits : ℕ → List PlanarSlice → ℕ → Prop
  | a, [], b => a = b
  | a, g :: w, b => g.pos + g.inp ≤ a ∧ Fits (a - g.inp + g.out) w b

/-- The number of colourings of the strands above a row by two colours, when the strands of the row
have the colours `R`, from left to right. -/
def colourings : List PlanarSlice → List Bool → ℕ
  | [], _ => 1
  | min p :: w, R => colourings w (R.take p ++ false :: false :: R.drop p) +
      colourings w (R.take p ++ true :: true :: R.drop p)
  | max p :: w, R =>
      match R.drop p with
      | x :: y :: B => if x = y then colourings w (R.take p ++ B) else 0
      | _ => 0
  | cross p _ :: w, R =>
      match R.drop p with
      | x :: y :: B => colourings w (R.take p ++ y :: x :: B)
      | _ => 0

/-! ### Moves -/

/-- **Planar isotopy.**  Two slices side by side exchange their heights; a minimum and a maximum
with a common strand are straightened; and a crossing is turned as it passes a maximum or a
minimum. -/
inductive IsotopyMove : List PlanarSlice → List PlanarSlice → Prop
  | exchange (g h : PlanarSlice) (d : ℕ) :
      IsotopyMove [g, h.setPos (g.pos + g.out + d)] [h.setPos (g.pos + g.inp + d), g]
  | straighten_left (p : ℕ) : IsotopyMove [min p, max (p + 1)] []
  | straighten_right (p : ℕ) : IsotopyMove [min (p + 1), max p] []
  | turn_max (p : ℕ) (x : Option Bool) :
      IsotopyMove [cross p x, max (p + 1)] [cross (p + 1) (x.map not), max p]
  | turn_min (p : ℕ) (x : Option Bool) :
      IsotopyMove [min p, cross (p + 1) x] [min (p + 1), cross p (x.map not)]

/-- **The virtual moves** VR1, VR2, VR3 and M: a virtual curl is removed, at a maximum or at a
minimum; two strands that cross virtually twice are separated; and a strand with virtual crossings
passes a virtual or real crossing. -/
inductive VirtualMove : List PlanarSlice → List PlanarSlice → Prop
  | curl_max (p : ℕ) : VirtualMove [cross p none, max p] [max p]
  | curl_min (p : ℕ) : VirtualMove [min p, cross p none] [min p]
  | cancel (p : ℕ) : VirtualMove [cross p none, cross p none] []
  | pass (p : ℕ) (x : Option Bool) : VirtualMove [cross p x, cross (p + 1) none, cross p none]
      [cross (p + 1) none, cross p none, cross (p + 1) x]

/-- **The real moves** R1ˢ, R2 and R3: a curl is spun to the other side of its strand; two strands
one of which crosses the other twice from above are separated; and of three strands that cross each
other, one above or below both others, one passes the crossing of the others. -/
inductive RealMove : List PlanarSlice → List PlanarSlice → Prop
  | spin (p : ℕ) (b : Bool) : RealMove [min (p + 1), cross p (some b), max (p + 1)]
      [min p, cross (p + 1) (some b), max p]
  | cancel (p : ℕ) (b : Bool) : RealMove [cross p (some b), cross p (some !b)] []
  | pass (p : ℕ) (b c d : Bool) (h : b = c ∨ c = d) :
      RealMove [cross p (some b), cross (p + 1) (some c), cross p (some d)]
        [cross (p + 1) (some d), cross p (some c), cross (p + 1) (some b)]

/-- **Overcrossings commute**: a strand that passes over two others passes their virtual
crossing. -/
inductive OverMove : List PlanarSlice → List PlanarSlice → Prop
  | over (p : ℕ) : OverMove [cross p (some true), cross (p + 1) (some true), cross p none]
      [cross (p + 1) none, cross p (some true), cross (p + 1) (some true)]

/-! ### Gauss diagrams -/

/-- The label of a strand below the place where it passes the letter number `t` of a Gauss diagram,
upwards or downwards: the number of letters passed so far, and whether the strand runs upwards. -/
def below (t : ℕ) (up : Bool) : ℕ × Bool := (if up then t else t + 1, up)

/-- The label of a strand above the place where it passes the letter number `t`. -/
def above (t : ℕ) (up : Bool) : ℕ × Bool := (if up then t + 1 else t, up)

/-- The slices `w` are read along the arc as the word `g`, when the strands below them have the
labels `R` and the strands above them the labels `R'`, from left to right.  The label of a strand is
the number of letters of `g` that have been passed before, and whether the arc runs upwards there.
The real crossings are the arrows `cs`, from the bottom to the top: the arrow points from the upper
to the lower strand, and its sign is positive exactly when the strand from the bottom left to the
top right is the upper one and both strands run upwards or both downwards, or neither. -/
def Reads {ι : Type*} (g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    List PlanarSlice → List (ℕ × Bool) → List (ℕ × Bool) → List (ι × ℤˣ) → Prop
  | [], R, R', cs => R = R' ∧ cs = []
  | min p :: w, R, R', cs => ∃ A B t up, A.length = p ∧ R = A ++ B ∧
      Reads g w (A ++ (t, up) :: (t, !up) :: B) R' cs
  | max p :: w, R, R', cs => ∃ A B t up, A.length = p ∧ R = A ++ (t, up) :: (t, !up) :: B ∧
      Reads g w (A ++ B) R' cs
  | cross p none :: w, R, R', cs => ∃ A B x y, A.length = p ∧ R = A ++ x :: y :: B ∧
      Reads g w (A ++ y :: x :: B) R' cs
  | cross p (some b) :: w, R, R', cs => ∃ A B s t up up' a cs', A.length = p ∧
      R = A ++ below s up :: below t up' :: B ∧ cs = a :: cs' ∧
      g[s]? = some (if b then .inl a else .inr a) ∧ g[t]? = some (if b then .inr a else .inl a) ∧
      a.2 = (if b = (up == up') then 1 else -1) ∧
      Reads g w (A ++ above t up' :: above s up :: B) R' cs'

end PlanarSlice

open PlanarSlice

/-- A **diagram of a long virtual knot in the plane**, in general position with respect to the
height: slices that fit one above the other, from one strand at the bottom to one strand at the top,
without closed curves.  So the strands form one arc, and when its lower end has one of two colours
there is only one colouring. -/
structure PlanarDiagram where
  /-- The slices, read upwards. -/
  slices : List PlanarSlice
  fits : Fits 1 slices 1
  colourings_eq : colourings slices [false] = 1

namespace PlanarDiagram

/-- A move of diagrams: consecutive slices are replaced as in `M`. -/
def Step (M : List PlanarSlice → List PlanarSlice → Prop) (D D' : PlanarDiagram) : Prop :=
  ∃ u v l l', M l l' ∧ D.slices = u ++ l ++ v ∧ D'.slices = u ++ l' ++ v

/-- `G` is the **Gauss diagram** of the diagram `D`: it is read along the arc from the bottom to the
top, and its arrows are the real crossings, each once. -/
def HasGaussDiagram (D : PlanarDiagram) (G : LongGaussDiagram) : Prop :=
  ∃ cs, Reads G.word D.slices [(0, true)] [(G.word.length, true)] cs ∧ cs.Perm (tails G.word)

end PlanarDiagram

end WKnot

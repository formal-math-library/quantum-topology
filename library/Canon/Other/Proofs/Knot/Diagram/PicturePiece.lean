import Canon.Other.Proofs.Knot.Diagram.PictureRegion
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingHoles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pieces of the picture of a link

In a region of the picture, an open round disc less some places, a link leaves a piece: strands running between numbered
points on the boundary of the region and circles that stay inside. Ends are given by places in
space and not by parameters, so that links with the same points and directions over a region have
the same piece.
The points on a rim are numbered anticlockwise from any of them, those at a crossing as the slots
of a code are.

## Main definitions

* `Link.IsRimList`, `Link.IsSlotList`: the numbered ends at a rim and at a crossing;
* `Link.IsPiece`: the piece of a link in a region;
* `Link.IsTangleIn`: the tangle code of a link over a disc.
-/

noncomputable section

open Set

namespace Canon

/-- A point of space with a flag that says whether a strand leaves a disc or crossing there. -/
abbrev PictureEnd : Type := EuclideanSpace ℝ (Fin 3) × Bool

/-- The numbering round a boundary of a region seen as the strands that set off into the region:
those that leave a hole and those that enter the disc. -/
def setsOff {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd) : ArcCode.Point k l → PictureEnd :=
  Sum.elim (fun y => hole y.1 y.2) fun o => ((rim o).1, !(rim o).2)

namespace Link

variable (L : Link)

/-- The speed with which the shadow moves away from a point, up to a positive factor. -/
def radialSpeed (c : ℝ × ℝ) (i : Fin L.numComponents) (s : ℝ) : ℝ :=
  ((L.shadow i s).1 - c.1) * (deriv (L.shadow i) s).1 +
    ((L.shadow i s).2 - c.2) * (deriv (L.shadow i) s).2

/-- The list `e` numbers anticlockwise the points of the link over a circle, at none of which it
is tangent to the cylinder and no two of which have one shadow; the flag says whether the strand
leaves the disc. -/
def IsRimList (c : ℝ × ℝ) (r : ℝ) {k : ℕ} (e : Fin k → PictureEnd) : Prop :=
  (∀ j, ∃ i s, L.curve i s = (e j).1 ∧ L.radialSpeed c i s ≠ 0 ∧
    ((e j).2 = true ↔ 0 < L.radialSpeed c i s)) ∧
  (∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
    ∃ j, (e j).1 = L.curve i s) ∧
  ∃ θ : Fin k → ℝ, StrictMono θ ∧ (∀ a b, θ b < θ a + 2 * Real.pi) ∧
    ∀ j, ((e j).1 0, (e j).1 1) = (c.1 + r * Real.cos (θ j), c.2 + r * Real.sin (θ j))

/-- The list `e` numbers as slots the four ends at a transversal crossing over the point `P`:
`0` and `2` on the lower strand, `1` and `3` on the upper one, the strands leaving by `2` and,
at a positive crossing, `1`. -/
def IsSlotList (P : ℝ × ℝ) {k : ℕ} (e : Fin k → PictureEnd) : Prop :=
  ∃ (h : k = 4) (u w : Fin L.numComponents × ℝ) (positive : Bool),
    L.shadow u.1 u.2 = P ∧ L.shadow w.1 w.2 = P ∧
    L.curve w.1 w.2 2 < L.curve u.1 u.2 2 ∧
    planeCross (deriv (L.shadow u.1) u.2) (deriv (L.shadow w.1) w.2) ≠ 0 ∧
    (positive = true ↔ 0 < planeCross (deriv (L.shadow u.1) u.2) (deriv (L.shadow w.1) w.2)) ∧
    (∀ i s, L.shadow i s = P → L.curve i s = L.curve u.1 u.2 ∨ L.curve i s = L.curve w.1 w.2) ∧
    ∀ j, e j = ![(L.curve w.1 w.2, false), (L.curve u.1 u.2, positive), (L.curve w.1 w.2, true),
      (L.curve u.1 u.2, !positive)] (Fin.cast h j)

/-- The list `e` numbers the ends at a hole. -/
def IsHoleList {k : ℕ} : PictureHole → (Fin k → PictureEnd) → Prop
  | .disc c r, e => L.IsRimList c r e
  | .crossing P, e => L.IsSlotList P e

/-- The link runs from `x` to `y` through `U`, which it does not meet at these two points. -/
def RunsThrough (U : Set (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (i : Fin L.numComponents) (s δ : ℝ), 0 < δ ∧ L.curve i s = x ∧ L.curve i (s + δ) = y ∧
    L.shadow i s ∉ U ∧ L.shadow i (s + δ) ∉ U ∧ ∀ u ∈ Ioo s (s + δ), L.shadow i u ∈ U

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The auxiliary piece of the link in a region: its numbered ends, the pairing by the strands
between them, and the circles inside; no crossing is left in the region. The points are those of
space over the picture, and nothing is taken up to isotopy. -/
structure IsPiece (R : PictureRegion d) (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd) {n : ℕ} (circle : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (arc : ArcCode.Point k l → ArcCode.Point k l) : Prop where
  proper : R.IsProper
  isHoleList : ∀ i, L.IsHoleList (R.hole i) (hole i)
  isRimList : L.IsRimList R.centre R.radius rim
  simple : ∀ i j s t, L.shadow i s ∈ R.interior → L.shadow i s = L.shadow j t →
    L.curve i s = L.curve j t
  arc_arc : Function.Involutive arc
  arc_flag : ∀ x, (setsOff hole rim (arc x)).2 = !(setsOff hole rim x).2
  runsThrough : ∀ x, (setsOff hole rim x).2 = true →
    L.RunsThrough R.interior (setsOff hole rim x).1 (setsOff hole rim (arc x)).1
  circle_injective : Function.Injective circle
  range_circle : range circle =
    {X | ∃ i, X = range (L.curve i) ∧ ∀ s, L.shadow i s ∈ R.interior}

/-- The code `T` is the tangle of the link over a disc: the piece there with the double points
`point` left out, the signs and the directions at the ends being read off. So it is the part of
the link diagram bounded inside the disc, as a tangle diagram.


-/
structure IsTangleIn (c : ℝ × ℝ) (r : ℝ) {m : ℕ} (T : VirtualTangleDiagram m)
    (point : Fin T.numCrossings → ℝ × ℝ) (ends : Fin T.numCrossings → Fin 4 → PictureEnd)
    (rim : Fin m → PictureEnd)
    (circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isPiece : L.IsPiece ⟨c, r, fun x => .crossing (point x)⟩ (fun x => ends x) rim circle
    fun x => (ArcCode.crossingPointEquiv _ m).symm
      (T.edge (ArcCode.crossingPointEquiv _ m x))
  isPositive_eq : ∀ x, T.isPositive x = (ends x 1).2
  isInward_eq : ∀ o, T.isInward o = !(rim o).2

end Link

end Canon

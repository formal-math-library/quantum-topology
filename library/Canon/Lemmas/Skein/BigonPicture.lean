/-
Pictures of the relations of the stated skein module of the bigon, in a box.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Ribbon.StackingComp

/-!
# Pictures of relations in a box

The vocabulary for the skein relation and the relation of the trivial loop of a bracket of the
stated tangles of the strip, read in the box of the framed tangles.

A picture sits in a chart `Skein.Bigon.pictureChart f g Z₀ κ` of the box, a product of three
maps of the line, in the coordinates `(ξ, θ, ζ)`: `ξ` across, `θ` the depth, `ζ` along the box.
Framed tangles are compared as sets of points with vectors (`Skein.Bigon.EqOff`) and are moved
by rules on points with vectors (`Skein.Bigon.IsMoveOf`).

## Main definitions

* `Skein.Bigon.EqOff B B' K`: the same framed set off `K`.
* `Skein.Bigon.IsMoveOf J B B'`: `B'` is the image of `B` under the rule `J`, and is fixed-end
  isotopic to `B`.
* `Skein.Bigon.pictureChart`, `Skein.Bigon.IsPictureChart`, `Skein.Bigon.pictureColumn`: the
  chart of a picture, and the column over a square of the chart.
* `Skein.Bigon.crossCore`, `Skein.Bigon.throughCore`, `Skein.Bigon.turnCore`,
  `Skein.Bigon.ringCore`: the cores of the crossing, of its two smoothings at a scale, and of
  the circle.
* `Skein.Bigon.IsPictureOn`, `Skein.Bigon.IsSkeinPicture`: a framed tangle is a picture over a
  square of the chart; three framed tangles are the picture of a skein triple.
* `Skein.Bigon.IsRegularColumn`, `Skein.Bigon.IsCleanOutside`, `Skein.Bigon.IsCleanSlab`: the
  positions of a framed tangle with respect to the column and to a slab of the box.
* `Skein.Bigon.IsAffineBall`: a ball of the thickened strip which is affine on the standard
  cube.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

section Box

variable {a c a' c' : ℕ}

/-- Two framed tangles in boxes of the same size are *the same framed set off `K`*: a point
outside `K` with a vector is a point of the first with its framing vector exactly when it is
one of the second.  Directions of the components are not compared. -/
def EqOff (B : FramedTangleB a c) (B' : FramedTangleB a' c') (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  B.width = B'.width ∧ B.height = B'.height ∧
    ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ K → (x ∈ B.framing ↔ x ∈ B'.framing)

/-- `B'` is the image of `B` under the rule `J` for points with vectors, and is fixed-end
isotopic to `B`. -/
def IsMoveOf (J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (B B' : FramedTangleB a c) : Prop :=
  B.FixedEndIsotopic B' ∧ B'.framing = J '' B.framing

/-- The chart of a picture in the box, in the coordinates `(ξ, θ, ζ)` of the picture: `ξ` across
(the direction of the walls of the strip), `θ` the height of the strip (the depth of the box),
`ζ` along the box.  For the strip: `f ξ = boxSigmoid (y₀ + ρ ξ)`, `g θ = -boxTanh (h₀ + ρ θ)`,
`Z₀ = (x₀ + 1) / 3`, `κ = ρ / 3`, where `(ξ, ζ) = (q₁ - q₀, q₀ + q₁)` in the coordinates `q` of
the ball of the relator. -/
def pictureChart (f g : ℝ → ℝ) (Z₀ κ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (f q.1, g q.2.1, Z₀ + κ * q.2.2)

/-- The data of a picture chart in a box of width `w` and height `h`. -/
def IsPictureChart (w h : ℝ) (f g : ℝ → ℝ) (Z₀ κ : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv f x) ∧ (∀ x, deriv g x < 0) ∧ 0 < κ ∧
    ∀ q : ℝ × ℝ × ℝ, |q.1| ≤ 3 → |q.2.2| ≤ 3 → pictureChart f g Z₀ κ q ∈ TangleB.openBox w h

/-- The column, in the direction of the depth of the box, over the square `|ξ|, |ζ| ≤ ρ` of the
chart. -/
def pictureColumn (f : ℝ → ℝ) (Z₀ κ ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ ξ ζ : ℝ, |ξ| ≤ ρ ∧ |ζ| ≤ ρ ∧ p.1 = f ξ ∧ p.2.2 = Z₀ + κ * ζ}

/-- A rounding of the absolute value with one nondegenerate minimum and no other critical
point.  (`Skein.smoothAbs` is not one: it has two more critical points on each side.) -/
def IsRoundAbs (m : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ m ∧ (∀ v, m (-v) = m v) ∧ (∀ v, 1 ≤ |v| → m v = |v|) ∧
    (∀ v, 0 < v → 0 < deriv m v) ∧ 0 < m 0 ∧ 0 < iteratedDeriv 2 m 0

/-- The cores of the two ribbons of the standard crossing (`Skein.overRibbon`,
`Skein.underRibbon`) in the coordinates `(ξ, θ, ζ)`: the upper one runs from the upper left to
the lower right. -/
def crossCore : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 = -q.2.2 ∧ q.2.1 = hill q.2.2} ∪ {q | q.1 = q.2.2 ∧ q.2.1 = -hill q.2.2}

/-- The `A`-smoothing at the scale `u` with the profile `m` and the depth `d`: two arcs which are
graphs over `ζ` (in the box: two strands without turning point). -/
def throughCore (m : ℝ → ℝ) (u : ℝ) (d : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.1| = u * m (q.2.2 / u) ∧ q.2.1 = d (q.1, q.2.2)}

/-- The `B`-smoothing at the scale `u` with the profile `m` and the depth `d`: two arcs which are
graphs over `ξ` (in the box: a cap below a cup). -/
def turnCore (m : ℝ → ℝ) (u : ℝ) (d : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.2.2| = u * m (q.1 / u) ∧ q.2.1 = d (q.1, q.2.2)}

/-- The circle of radius `u` at depth `0`. -/
def ringCore (u : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2.2 ^ 2 = u ^ 2 ∧ q.2.1 = 0}

/-- Over the square `|ξ|, |ζ| ≤ ρ` of the chart the framed tangle `B` is the image of the curves
`P`, with framing vectors towards the viewer (positive multiples of `(0, -1, 0)`), and nothing
else: the column is free. -/
def IsPictureOn (f g : ℝ → ℝ) (Z₀ κ ρ : ℝ) (P : Set (ℝ × ℝ × ℝ)) (B : FramedTangleB a c) :
    Prop :=
  (∀ q ∈ P, |q.1| ≤ ρ → |q.2.2| ≤ ρ → ∃ l : ℝ, 0 < l ∧
    (pictureChart f g Z₀ κ q, l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∈ B.framing) ∧
  ∀ x ∈ B.framing, x.1 ∈ pictureColumn f Z₀ κ ρ →
    ∃ q ∈ P, x.1 = pictureChart f g Z₀ κ q ∧ ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- **The picture of a skein triple in the box, at the scale `u`.**  Over the square of half
side `5/2` of the chart the three framed tangles are the crossing, the `A`-smoothing and the
`B`-smoothing at the scale `u`, and nothing else; outside the column over the square of half
side `2 u` they are the same framed set.

`A` and `B` are meant in the strip.  The coordinates `(ξ, ζ)` reverse its orientation, so the box
shows the mirror image of the triple (`Skein.Bigon.boxRot_image_stdCore`), in which the strands
without turning point would be the `B`-smoothing. -/
def IsSkeinPicture (f g : ℝ → ℝ) (Z₀ κ : ℝ) (m : ℝ → ℝ) (u : ℝ) {aA cA aB cB : ℕ}
    (Bp : FramedTangleB a c) (BA : FramedTangleB aA cA) (BB : FramedTangleB aB cB) : Prop :=
  IsPictureOn f g Z₀ κ (5 / 2) crossCore Bp ∧
  (∃ d, IsPictureOn f g Z₀ κ (5 / 2) (throughCore m u d) BA) ∧
  (∃ d, IsPictureOn f g Z₀ κ (5 / 2) (turnCore m u d) BB) ∧
  EqOff Bp BA (pictureColumn f Z₀ κ (2 * u)) ∧ EqOff Bp BB (pictureColumn f Z₀ κ (2 * u))

/-- The part of `B` in the column of a chart consists of regular strands away from the levels of
the centre, lies over the small square at these levels, and over the square of half side `5/8`
at the levels within `5 κ / 8` of the centre.  (True for the crossing, whose points have
`|ξ| = |ζ|`, and for a tangle which does not meet the column.) -/
def IsRegularColumn (f : ℝ → ℝ) (Z₀ κ : ℝ) (B : FramedTangleB a c) : Prop :=
  (∀ j ∈ B.toTangleB.jets, j.1 ∈ pictureColumn f Z₀ κ (5 / 2) → κ / 8 < |j.1.2.2 - Z₀| →
    j.2.2.2 ≠ 0) ∧
  (∀ p ∈ B.toTangleB.carrier, ∀ q ∈ B.toTangleB.carrier, p ∈ pictureColumn f Z₀ κ (5 / 2) →
    κ / 8 < |p.2.2 - Z₀| → q.2.2 = p.2.2 → p ≠ q → p.1 ≠ q.1) ∧
  (∀ p ∈ B.toTangleB.carrier, p ∈ pictureColumn f Z₀ κ (5 / 2) → |p.2.2 - Z₀| ≤ κ / 8 →
    p ∈ pictureColumn f Z₀ κ (1 / 8)) ∧
  ∀ p ∈ B.toTangleB.carrier, p ∈ pictureColumn f Z₀ κ (5 / 2) → |p.2.2 - Z₀| ≤ 5 / 8 * κ →
    p ∈ pictureColumn f Z₀ κ (5 / 8)

/-- `B` has a *clean slab* between the levels `p < q` which reads the word `W`: the two levels
are regular, the framing is `(0, -1, 0)` between them and the diagram reads `W` there. -/
def IsCleanSlab (B : FramedTangleB a c) (p q : ℝ) (W : List (Slab TangleB.RibbonCat.sig)) :
    Prop :=
  0 < p ∧ p < q ∧ q < B.height ∧ (∃ l, B.toTangleB.IsLevelWord 0 B.width p l) ∧
    (∃ l, B.toTangleB.IsLevelWord 0 B.width q l) ∧
    (∀ x ∈ B.framing, x.1.2.2 ∈ Icc p q → x.2 = (0, -1, 0)) ∧
    B.toTangleB.IsWordIn 0 B.width p q [] W

/-- The part of `T` outside the small column of a chart is clean in the slab `|z - Z₁| ≤ κ r`:
it is vertical, in the plane `y = 0`, with the framing `(0, -1, 0)`. -/
def IsCleanOutside (f : ℝ → ℝ) (Z₁ κ r : ℝ) (T : FramedTangleB a c) : Prop :=
  (∀ x ∈ T.framing, |x.1.2.2 - Z₁| ≤ κ * r → x.1 ∉ pictureColumn f Z₁ κ (1 / 8) →
    x.1.2.1 = 0 ∧ x.2 = (0, -1, 0)) ∧
  ∀ j ∈ T.toTangleB.jets, |j.1.2.2 - Z₁| ≤ κ * r → j.1 ∉ pictureColumn f Z₁ κ (1 / 8) →
    j.2.1 = 0 ∧ j.2.2.1 = 0

end Box

section Strip

/-- The ball `φ` is affine on the standard cube, turned by `45` degrees: `q₀ + q₁` runs across
the strip, `q₁ - q₀` along the walls, `q₂` is the height. -/
def IsAffineBall (x₀ y₀ h₀ ρ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop :=
  0 < ρ ∧ ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 3) →
    ((φ q).1.1 : ℝ) = x₀ + ρ * (q 0 + q 1) ∧ (φ q).1.2 = y₀ + ρ * (q 1 - q 0) ∧
      (φ q).2 = h₀ + ρ * q 2

end Strip

end Skein.Bigon

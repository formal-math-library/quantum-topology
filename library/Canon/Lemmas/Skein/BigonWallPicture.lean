/-
The pictures in the box of the tangles of the strip near a wall: legs and turns.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Skein.BigonInsertion
import Canon.Lemmas.Skein.BigonBracketRules
import Canon.Lemmas.Skein.BigonRightWord

/-!
# Pictures at a wall of the box: legs and turns

The map `Skein.Bigon.boxMap` sends the thickened strip to the unit box; a wall of the strip goes
to a face of the box (the right wall to the top, the left wall to the bottom).  The segment
orthogonal to a wall through its point `e = (y, h)` goes to a *leg* `Skein.Bigon.legPt e`, a
curve which is a vertical line away from the faces and near them.  A tangle of the strip in
normal form near a wall is, in the box, a union of legs (`Skein.Bigon.legs`) and, for the
members of a boundary relation, one *turn* between two legs (`Skein.Bigon.turn`), a cup or a cap.

This file has the vocabulary of these pictures (`Skein.Bigon.IsOrdered`,
`Skein.Bigon.IsPictureAbove`, `Skein.Bigon.IsPictureBelow`, `Skein.Bigon.IsCleanTopSlab`,
`Skein.Bigon.IsCleanBotSlab`) and the tools which read them.
-/

open Set Skein Skein.KRel Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-! ### The vocabulary -/

/-- The point at the level `z` of the *leg* of the box over the point `e = (y, h)` of a wall of
the strip: the image under `Skein.Bigon.boxMap` of the point `((z, y), h)` of the segment
orthogonal to the wall.  For `1/9 ≤ z ≤ 8/9` the leg is the vertical line through
`(boxSigmoid y, -boxTanh h)`; for `z ≤ 1/18` and for `17/18 ≤ z` it is the vertical line through
`(boxSigmoid h, 0)`. -/
def legPt (e : ℝ × ℝ) (z : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - boxCut z) * boxSigmoid e.1 + boxCut z * boxSigmoid e.2,
    -((1 - boxCut z) * boxTanh e.2), z)

/-- The legs over the points of the list `E`. -/
def legs (E : List (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ e ∈ E, p = legPt e p.2.2}

/-- The point of the parameter `τ` of the *turn* from the leg over `e₀` to the leg over `e₁`
with the turning level `z₀`: for `τ ≤ -1` a point of the first leg, for `1 ≤ τ` a point of the
second leg, at the level `z₀ + m τ²`.  For `0 < m` the turn is a cup, for `m < 0` a cap. -/
def turnPt (e₀ e₁ : ℝ × ℝ) (z₀ m τ : ℝ) : ℝ × ℝ × ℝ :=
  legPt (e₀ + Real.smoothTransition ((τ + 1) / 2) • (e₁ - e₀)) (z₀ + m * τ ^ 2)

/-- The turn from the leg over `e₀` to the leg over `e₁`. -/
def turn (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) : Set (ℝ × ℝ × ℝ) :=
  range (turnPt e₀ e₁ z₀ m)

/-- The points of the list `E` of points of a wall are *in order*: the second coordinate and
the height increase together along the list. -/
def IsOrdered (E : List (ℝ × ℝ)) : Prop :=
  E.Pairwise fun e e' => e.1 < e'.1 ∧ e.2 < e'.2

/-- From the level `ζ` up to the top, the framed tangle `B` of the unit box is the set `P`, with
framing vectors towards the viewer (positive multiples of `(0, -1, 0)`). -/
def IsPictureAbove (ζ : ℝ) (P : Set (ℝ × ℝ × ℝ)) (B : FramedTangleB a c) : Prop :=
  B.width = 1 ∧ B.height = 1 ∧
    (∀ p : ℝ × ℝ × ℝ, ζ ≤ p.2.2 → p.2.2 ≤ 1 → (p ∈ B.toTangleB.carrier ↔ p ∈ P)) ∧
    ∀ x ∈ B.framing, ζ ≤ x.1.2.2 → ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- From the bottom up to the level `ζ`, the framed tangle `B` of the unit box is the set `P`,
with framing vectors towards the viewer. -/
def IsPictureBelow (ζ : ℝ) (P : Set (ℝ × ℝ × ℝ)) (B : FramedTangleB a c) : Prop :=
  B.width = 1 ∧ B.height = 1 ∧
    (∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → p.2.2 ≤ ζ → (p ∈ B.toTangleB.carrier ↔ p ∈ P)) ∧
    ∀ x ∈ B.framing, x.1.2.2 ≤ ζ → ∃ l : ℝ, 0 < l ∧ x.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ)

/-- `B` has a *clean top slab* from the level `p` which reads the word `W`: the level `p` is
regular, from `p` up to the top the framing is `(0, -1, 0)` and the diagram reads `W`, and the
tangle is vertical near the top. -/
def IsCleanTopSlab (B : FramedTangleB a c) (p : ℝ) (W : List (Slab TangleB.RibbonCat.sig)) :
    Prop :=
  0 < p ∧ p < B.height ∧ (∃ l, B.toTangleB.IsLevelWord 0 B.width p l) ∧
    (∀ x ∈ B.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0)) ∧
    B.toTangleB.IsVerticalAt B.height ∧ B.toTangleB.IsWordIn 0 B.width p B.height [] W

/-- `B` has a *clean bottom slab* up to the level `q` which reads the word `W`. -/
def IsCleanBotSlab (B : FramedTangleB a c) (q : ℝ) (W : List (Slab TangleB.RibbonCat.sig)) :
    Prop :=
  0 < q ∧ q < B.height ∧ (∃ l, B.toTangleB.IsLevelWord 0 B.width q l) ∧
    (∀ x ∈ B.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0)) ∧
    B.toTangleB.IsVerticalAt 0 ∧ B.toTangleB.IsWordIn 0 B.width 0 q [] W

end Skein.Bigon

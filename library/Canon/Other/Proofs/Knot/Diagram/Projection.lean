import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Diagrams of links

A link is in general position when its projection to the `xy`-plane is an immersion whose only
singularities are transversal double points. Such a link has a diagram, and a diagram represents
every link isotopic to one that it is the projection of.
-/

noncomputable section

namespace Canon

namespace Link

variable (L : Link)

/-- The vertical projection of a component to the `xy`-plane. -/
def shadow (i : Fin L.numComponents) (t : ℝ) : ℝ × ℝ := (L.curve i t 0, L.curve i t 1)

/-- The cross product of two plane vectors. -/
def planeCross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A parameter whose projection is shared with a parameter in `[0, 1)` that does not differ
from it by a whole period on the same component. -/
def IsDoublePoint (p : Fin L.numComponents × ℝ) : Prop :=
  ∃ q : Fin L.numComponents × ℝ, q.2 ∈ Set.Ico (0 : ℝ) 1 ∧
    ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) ∧ L.shadow q.1 q.2 = L.shadow p.1 p.2

/-- General position for the vertical projection: the projected curves are immersed, no point
is covered more than twice and every double point is transversal.

-/
structure IsGeneric : Prop where
  immersed : ∀ i t, deriv (L.shadow i) t ≠ 0
  double : ∀ p q r : Fin L.numComponents × ℝ,
    p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 → r.2 ∈ Set.Ico (0 : ℝ) 1 →
    L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.shadow p.1 p.2 = L.shadow r.1 r.2 →
    p = q ∨ p = r ∨ q = r
  transverse : ∀ p q : Fin L.numComponents × ℝ,
    p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 → p ≠ q →
    L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0

end Link

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The slot by which a strand leaves a crossing; `true` is the upper strand. -/
def outSlot (c : Fin D.numCrossings) (over : Bool) : Fin 4 :=
  if over then (if D.isPositive c then 1 else 3) else 2

/-- The slot by which a strand enters a crossing; `true` is the upper strand. -/
def inSlot (c : Fin D.numCrossings) (over : Bool) : Fin 4 :=
  if over then (if D.isPositive c then 3 else 1) else 0

/-- The map `strand` places the two strands through each crossing of `D` on the link `L` so that
they are exactly the double points, the upper one higher, with the right sign, each edge leading
from one visit of a crossing to the next along the component, and the free circles counting the
other components. -/
def IsProjectionVia (L : Link)
    (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ) : Prop :=
  Function.Injective strand ∧
  (∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p) ∧
  (∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
      L.shadow (strand (c, false)).1 (strand (c, false)).2 ∧
    L.curve (strand (c, false)).1 (strand (c, false)).2 2 <
      L.curve (strand (c, true)).1 (strand (c, true)).2 2 ∧
    (D.isPositive c = true ↔
      0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
        (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2))) ∧
  (∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
    (strand (c', b')).1 = (strand (c, b)).1 ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
      ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
        ¬ L.IsDoublePoint ((strand (c, b)).1, u)) ∧
  D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i}

/-- The diagram `D` is the vertical projection of the link `L`: the link is in general position
and the two strands through each crossing can be placed on it so that they are exactly the
double points, the upper one higher, with the right sign, each edge leading from one visit of a
crossing to the next along the component, and the free circles counting the other components.

-/
def IsProjectionOf (L : Link) : Prop :=
  L.IsGeneric ∧ ∃ strand, D.IsProjectionVia L strand

/-- A diagram represents an oriented link when it is the projection of a link ambient isotopic
to it.
-/
def Represents (L : Link) : Prop := ∃ L' : Link, L.IsIsotopic L' ∧ D.IsProjectionOf L'

end LinkDiagram

/-- An unoriented diagram represents a link when, oriented in some way, it represents the link
with some of its components reversed.
-/
def UnorientedDiagram.Represents (D : UnorientedDiagram) (L : Link) : Prop :=
  ∃ D' : LinkDiagram, D'.toUnorientedDiagram.IsIso D ∧
    ∃ r : Fin L.numComponents → Bool, D'.Represents (L.reverseComponents r)

/-- The crossing number of the link is at most `n`: some diagram of it has at most `n` crossings.

-/
def Link.HasCrossingNumberLE (L : Link) (n : ℕ) : Prop :=
  ∃ D : LinkDiagram, D.Represents L ∧ D.numCrossings ≤ n

end Canon

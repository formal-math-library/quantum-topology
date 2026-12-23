/-
Foams in space.
-/
import Canon.LinkPoly.FoamEvaluation.Foam
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Foams in space

A foam lies in space `ℝ³` when its vertices are placed there so that the triangles make up an
embedded polyhedron and the cyclic order around every binding is that of the left-hand rule.

Space is written as `(ℝ × ℝ) × ℝ`, the plane times the vertical line, with its usual orientation.

## Main definitions

* `GlFoam.det3`: the determinant of three vectors of space.
* `GlFoam.Foam.IsEmbedded`: the foam is placed in space by a map of its vertices.
-/

namespace GlFoam

open Triangulation

/-- The determinant of three vectors of space, in the usual orientation. -/
def det3 (a b c : (ℝ × ℝ) × ℝ) : ℝ :=
  a.1.1 * (b.1.2 * c.2 - b.2 * c.1.2) - a.1.2 * (b.1.1 * c.2 - b.2 * c.1.1) +
    a.2 * (b.1.1 * c.1.2 - b.1.2 * c.1.1)

/-- The three vectors `u`, `v`, `w` are met in this cyclic order when one turns around the
direction `d` by the right-hand rule: of the three successive pairs at least two turn positively
about `d`. -/
def RightHandOrder (d u v w : (ℝ × ℝ) × ℝ) : Prop :=
  (0 < det3 d u v ∧ 0 < det3 d v w) ∨ (0 < det3 d v w ∧ 0 < det3 d w u) ∨
    (0 < det3 d w u ∧ 0 < det3 d u v)

/-- The three vectors `u`, `v`, `w` are met in this cyclic order when one turns around the
direction `d` by the left-hand rule: turning by the right-hand rule meets them as `u`, `w`, `v`. -/
def LeftHandOrder (d u v w : (ℝ × ℝ) × ℝ) : Prop :=
  RightHandOrder d u w v

variable {α : Type} [DecidableEq α]

/-- The foam lies in space with its vertices at the points `place v`: different vertices have
different places, the triangles are non-degenerate and two of them meet only in the triangle, edge
or point spanned by their common vertices, and at every binding, directed as its thin sides are,
the cyclic order of the three facets agrees with the left-hand rule: turning by the left hand one
meets a side `s`, then `prev (prev s)`, then `prev s`.

See more: robert-wagner-closed-formula-evaluation p.20
Convention: foams in space are piecewise linear; a foam gives the cyclic order by its predecessor map prev, so the order runs s, prev (prev s), prev s. -/
def Foam.IsEmbedded (F : Foam α) (place : α → (ℝ × ℝ) × ℝ) : Prop :=
  Set.InjOn place (points F.vertex : Set α) ∧
    (∀ t, AffineIndependent ℝ (place ∘ F.vertex t)) ∧
    (∀ t t', convexHull ℝ (Set.range (place ∘ F.vertex t)) ∩
        convexHull ℝ (Set.range (place ∘ F.vertex t')) ⊆
      convexHull ℝ (place '' (Set.range (F.vertex t) ∩ Set.range (F.vertex t')))) ∧
    ∀ s, IsThick F.vertex F.prev s →
      LeftHandOrder (place (tail F.vertex s) - place (head F.vertex s))
        (place (F.vertex s.1 (s.2 + 2)) - place (head F.vertex s))
        (place (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2)) -
          place (head F.vertex s))
        (place (F.vertex (F.prev s).1 ((F.prev s).2 + 2)) - place (head F.vertex s))

end GlFoam

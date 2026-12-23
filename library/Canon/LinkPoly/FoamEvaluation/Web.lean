/-
Plane webs with flow: the objects between which gl_N foams run.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Plane webs

A web, or MOY graph, is an oriented trivalent graph in the plane whose edges carry positive
integers, the thicknesses, such that at every vertex the thicknesses that come in add up to those
that go out.  Circles without vertices are allowed.

Webs are drawn here with finitely many straight segments.  An edge of the graph is a chain of
segments, and the points where two segments of a chain meet have degree two.

## Main definitions

* `GlFoam.PlaneWeb`: a web drawn in the plane with straight segments.
* `GlFoam.PlaneWeb.IsGl`: all thicknesses are at most `N`.
-/

namespace GlFoam

/-- A web in the plane, drawn with `numEdges` oriented straight segments, each with a positive
thickness.  Two segments meet at most in a common end point, and at every end point two or three
segments meet, with the thickness that comes in equal to the thickness that goes out.  So an end
point of degree two lies inside an edge of the graph, which has one thickness and one direction,
and an end point of degree three is a vertex at which two thin edges of thicknesses `a` and `b`
and a thick edge of thickness `a + b` meet, the thin edges both coming in or both going out.  A
circle without vertices is a closed polygon.  The web may be empty.

See more: robert-wagner-closed-formula-evaluation p.31
See more: robert-wagner-closed-formula-evaluation p.15
Convention: webs are piecewise linear and come with their division into segments; thicknesses are positive, an edge of thickness `0` being left out as in the source's remark on such edges. -/
structure PlaneWeb where
  /-- The number of segments. -/
  numEdges : ℕ
  /-- The point at which a segment starts. -/
  tail : Fin numEdges → ℝ × ℝ
  /-- The point at which a segment ends. -/
  head : Fin numEdges → ℝ × ℝ
  /-- The thickness of a segment. -/
  thickness : Fin numEdges → ℕ
  /-- Thicknesses are positive. -/
  thickness_pos : ∀ e, 0 < thickness e
  /-- A segment is not a point. -/
  tail_ne_head : ∀ e, tail e ≠ head e
  /-- Two different segments have nothing but a common end point in common. -/
  meet : ∀ e e', e ≠ e' → segment ℝ (tail e) (head e) ∩ segment ℝ (tail e') (head e') ⊆
    ({tail e, head e} : Set (ℝ × ℝ)) ∩ {tail e', head e'}
  /-- At every end point two or three segments meet. -/
  degree : ∀ p, (p ∈ Set.range tail ∪ Set.range head) →
    (Finset.univ.filter fun e => tail e = p ∨ head e = p).card ∈ ({2, 3} : Finset ℕ)
  /-- What comes in at a point goes out of it. -/
  flow : ∀ p, ∑ e ∈ Finset.univ.filter (fun e => head e = p), thickness e =
    ∑ e ∈ Finset.univ.filter (fun e => tail e = p), thickness e

namespace PlaneWeb

/-- The empty web. -/
def empty : PlaneWeb where
  numEdges := 0
  tail := Fin.elim0
  head := Fin.elim0
  thickness := Fin.elim0
  thickness_pos e := e.elim0
  tail_ne_head e := e.elim0
  meet e := e.elim0
  degree p hp := by
    rcases hp with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e.elim0
  flow p := by simp

/-- The points at which segments of a web end, as a finite set. -/
noncomputable def points (Γ : PlaneWeb) : Finset (ℝ × ℝ) := by
  classical exact Finset.univ.image Γ.tail ∪ Finset.univ.image Γ.head

/-- The point `p` is a vertex of the web: three segments meet there. -/
def IsVertex (Γ : PlaneWeb) (p : ℝ × ℝ) : Prop :=
  (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card = 3

/-- The web is a `gl_N` web: all its thicknesses lie in `{1, …, N}`.

See more: robert-wagner-closed-formula-evaluation p.31
Convention: thicknesses are at least `1`, the source's edges of thickness `0` being left out. -/
def IsGl (Γ : PlaneWeb) (N : ℕ) : Prop :=
  ∀ e, Γ.thickness e ≤ N

end PlaneWeb

end GlFoam

/-
Surfaces in patterned cell complexes, given by their points and arcs on the regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Mathlib.Logic.Equiv.Fintype

/-!
# Curve patterns in a patterned cell complex

A surface in general position leaves finitely many points on every edge and disjoint arcs between
them in every region, and avoids the caps. Filling each closed curve left on the sphere of a cell
with a disc gives a surface back, so a pattern of points and arcs stands for a surface. Its flags
are the points seen from the regions: flipping changes the side of a polygon at a point, the arc
changes the end of a side and the gluing changes the polygon.

## Main definitions

* `PatternedComplex.Pattern`: points and arcs, with `Pattern.flipPoint` and `Pattern.gluePoint`.
* `PatternedComplex.Pattern.eulerChar`, `PatternedComplex.Pattern.crossings`.
* `PatternedComplex.Pattern.IsConnected`, `PatternedComplex.Pattern.IsDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The places along the rims for given numbers of points on the darts: the tail of a dart is its
place `0` and its points follow in order. -/
abbrev Place (count : Fin C.size → ℕ) : Type :=
  Σ d : Fin C.size, Fin (count d + 1)

/-- The points for given numbers of points on the darts, counted from the tail. -/
abbrev Point (count : Fin C.size → ℕ) : Type :=
  Σ d : Fin C.size, Fin (count d)

/-- A point as a place. -/
def Point.place {count : Fin C.size → ℕ} (p : Point count) : Place count :=
  ⟨p.1, p.2.succ⟩

/-- The place after a place along the rim of its region. -/
def succPlace (count : Fin C.size → ℕ) (x : Place count) : Place count :=
  if h : x.2.1 < count x.1 then ⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ else ⟨C.next x.1, 0⟩

/-- The place `r` comes strictly after `p` and before `q` along the rim of the region of `p`. -/
def Between {count : Fin C.size → ℕ} (p q r : Place count) : Prop :=
  ∃ k, 0 < k ∧ (succPlace count)^[k] p = r ∧ ∀ j ≤ k, (succPlace count)^[j] p ≠ q

/-- Two places are equal when their darts and their numbers are. -/
theorem Place.ext_val {count : Fin C.size → ℕ} {x y : Place count} (h₁ : x.1 = y.1)
    (h₂ : x.2.1 = y.2.1) : x = y := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  subst h₁
  exact congrArg (Sigma.mk d) (Fin.ext h₂)

/-- Two points are equal when their darts and their numbers are. -/
theorem Point.ext_val {count : Fin C.size → ℕ} {p q : Point count} (h₁ : p.1 = q.1)
    (h₂ : p.2.1 = q.2.1) : p = q := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  subst h₁
  exact congrArg (Sigma.mk d) (Fin.ext h₂)

/-- Points carried along a permutation of the darts that reverses the edges it moves and keeps
their numbers. -/
def reversePoint (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d) {count : Fin C.size → ℕ}
    (hc : ∀ d, count (f d) = count d) : Perm (Point count) :=
  let g : Point count → Point count := fun p =>
    if f p.1 = p.1 then p
    else ⟨f p.1, ⟨count p.1 - 1 - p.2.1, by have := p.2.2; rw [hc]; omega⟩⟩
  have hg : Function.Involutive g := fun p => by
    by_cases h : f p.1 = p.1
    · simp [g, h]
    · have h' : f (f p.1) ≠ f p.1 := fun e => h (f.injective e)
      simp only [g, if_neg h, if_neg h']
      refine Point.ext_val (hf _) ?_
      have := p.2.2
      simp only [hc]
      omega
  hg.toPerm g

variable (C)

/-- Points and arcs of a surface in general position. -/
structure Pattern where
  /-- The number of points on the edge of a dart. -/
  count : Fin C.size → ℕ
  /-- An edge has one number seen from both its ends. -/
  count_flip : ∀ d, count (C.flip d) = count d
  /-- Glued edges have one number. -/
  count_glue : ∀ d, count (C.glue d) = count d
  /-- Caps are avoided. -/
  count_eq_zero_of_cap : ∀ d, C.kind d = .cap → count d = 0
  /-- The other end of the arc at a point in its region. -/
  arc : Perm (Point count)
  /-- An arc has two ends, seen from each other. -/
  arc_arc : ∀ p, arc (arc p) = p
  /-- An arc has two different ends. -/
  arc_ne : ∀ p, arc p ≠ p
  /-- An arc stays in its region. -/
  sameRegion_arc : ∀ p, C.SameRegion p.1 (arc p).1
  /-- The arcs of a region are disjoint. -/
  between_arc : ∀ p q, Between p.place (arc p).place q.place →
    Between p.place (arc p).place (arc q).place
  /-- Glued regions carry the same arcs. -/
  arc_glue : ∀ p, arc (reversePoint C.glue C.glue_glue count_glue p) =
    reversePoint C.glue C.glue_glue count_glue (arc p)

namespace Pattern

variable {C} (P : C.Pattern)

/-- A point seen from the other region of its cell at the edge. -/
def flipPoint : Perm (Point P.count) :=
  reversePoint C.flip C.flip_flip P.count_flip

/-- A point seen from the glued region, itself on lakes. -/
def gluePoint : Perm (Point P.count) :=
  reversePoint C.glue C.glue_glue P.count_glue

/-- Glued regions carry the same arcs, said for `gluePoint`. -/
theorem arc_gluePoint (p : Point P.count) : P.arc (P.gluePoint p) = P.gluePoint (P.arc p) :=
  P.arc_glue p

/-- The gap just before a point. -/
def gapBefore (p : Point P.count) : Place P.count :=
  ⟨p.1, p.2.castSucc⟩

/-- Vertices less sides plus polygons of the surface. -/
noncomputable def eulerChar : ℤ :=
  (numCircles P.flipPoint P.gluePoint : ℤ) - numCircles P.arc P.gluePoint +
    numCircles P.arc P.flipPoint

/-- The points on marked edges, each once: they are seen from two darts of lakes. -/
def crossings : ℕ :=
  (∑ d with C.mark d ∧ C.kind d = .lake, P.count d) / 2

/-- The surface is connected. -/
def IsConnected : Prop :=
  ∀ p q, Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q

/-- The surface is a disc: connected, with boundary, of Euler characteristic one. -/
def IsDisc : Prop :=
  P.IsConnected ∧ P.eulerChar = 1 ∧ ∃ p : Point P.count, C.kind p.1 = .lake

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex

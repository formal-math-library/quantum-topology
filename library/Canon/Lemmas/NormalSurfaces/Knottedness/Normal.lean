/-
Normal surfaces in patterned cell complexes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# Normal patterns

A pattern is normal when, on the sphere of every cell, each of its curves crosses an edge at most
once and the edges it crosses obey the rules of `PatternedComplex.IsNormalCrossing`, on which the
bound on the complexity of the cut cells rests.

## Main definitions

* `PatternedComplex.Pattern.SameCurve`, `PatternedComplex.Pattern.Crosses`,
  `PatternedComplex.Pattern.curveDarts`.
* `PatternedComplex.Pattern.IsNormal`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

/-- Two points are on one curve of the surface on the sphere of a cell. -/
def SameCurve (p q : Point P.count) : Prop :=
  circleSetoid P.arc P.flipPoint p q

/-- The curve at a point crosses the edge of a dart. -/
def Crosses (p : Point P.count) (d : Fin C.size) : Prop :=
  ∃ i : Fin (P.count d), P.SameCurve p ⟨d, i⟩

open Classical in
/-- The darts of the edges that the curve at a point crosses. -/
noncomputable def curveDarts (p : Point P.count) : Finset (Fin C.size) :=
  Finset.univ.filter (P.Crosses p)

variable {P}

/-- A point is on its own curve. -/
theorem SameCurve.refl (p : Point P.count) : P.SameCurve p p :=
  Setoid.refl' _ p

/-- Being on one curve is symmetric. -/
theorem SameCurve.symm {p q : Point P.count} (h : P.SameCurve p q) : P.SameCurve q p :=
  Setoid.symm' _ h

/-- Being on one curve is transitive. -/
theorem SameCurve.trans {p q r : Point P.count} (h : P.SameCurve p q) (h' : P.SameCurve q r) :
    P.SameCurve p r :=
  Setoid.trans' _ h h'

variable (P)

/-- The ends of an arc are on one curve. -/
theorem sameCurve_arc (p : Point P.count) : P.SameCurve p (P.arc p) :=
  circleSetoid_left P.arc P.flipPoint p

/-- The two sides of a point are on one curve. -/
theorem sameCurve_flipPoint (p : Point P.count) : P.SameCurve p (P.flipPoint p) :=
  circleSetoid_right P.arc P.flipPoint p

/-- A normal pattern. -/
structure IsNormal : Prop where
  /-- A curve crosses an edge at most once. -/
  edge_once : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j
  /-- The edges crossed by one curve obey the rules. -/
  isNormalCrossing : ∀ p, C.IsNormalCrossing (P.curveDarts p)

variable {P}

/-- The arcs of a normal pattern join different darts. -/
theorem IsNormal.arc_fst_ne (h : P.IsNormal) (p : Point P.count) : (P.arc p).1 ≠ p.1 := by
  obtain ⟨d, i⟩ := p
  intro e
  have hp : P.arc ⟨d, i⟩ = ⟨d, ⟨(P.arc ⟨d, i⟩).2.1, (congrArg P.count e) ▸ (P.arc ⟨d, i⟩).2.2⟩⟩ :=
    Point.ext_val e rfl
  have hs := P.sameCurve_arc ⟨d, i⟩
  rw [hp] at hs
  have hij := h.edge_once d i _ hs
  exact P.arc_ne ⟨d, i⟩ (hp.trans (congrArg (Sigma.mk d) hij).symm)

/-- The arcs of a normal pattern are determined by their numbers. -/
theorem IsNormal.isArcSystem (h : P.IsNormal) : IsArcSystem P.arc :=
  ⟨P.arc_arc, P.sameRegion_arc, P.between_arc, h.arc_fst_ne⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex

/-
Rims of discs that are null in the surface on which they lie.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut

/-!
# Null rims

Values at the points of a surface, equal at the two flags of a point of a polygon and with equal
quotients along a side from both of its polygons, are the cocycles of the surface.  A pattern of
the complex cut along the surface has a null rim when for every such labelling the frames of the
polygons carry values at the rim that agree along the rim, so that its holonomy is trivial.

## Main definitions

* `PatternedComplex.Pattern.IsFlatLabelling`: the cocycles.
* `PatternedComplex.Pattern.IsRimNull`: null rims.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- Values that are equal from both sides of a point and whose steps along a side agree from both
of its polygons. -/
def IsFlatLabelling {G : Type} [Group G] (P : C.Pattern) (ψ : Point P.count → G) : Prop :=
  (∀ p, ψ (P.flipPoint p) = ψ p) ∧ ∀ p,
    (ψ (P.gluePoint p))⁻¹ * ψ (P.arc (P.gluePoint p)) = (ψ p)⁻¹ * ψ (P.arc p)

/-- The rim of a pattern of the cut complex is null in the surface: `lam` carries the values of
the polygon at a point of the rim to those of one potential, so it is constant along an arc in a
polygon and changes as the polygons do across their common side. -/
def IsRimNull (D : (C.cut P).Pattern) : Prop :=
  ∀ (G : Type) [Group G] (ψ : Point P.count → G), IsFlatLabelling P ψ →
    ∃ lam : Point D.count → G, ∀ (q : Point D.count) (p : Point P.count),
      q.1 = cutEquiv P (.beside p) → lam (D.arc q) = lam q ∧
        lam (D.flipPoint (D.gluePoint (D.flipPoint q))) * ψ (P.gluePoint (P.arc p)) =
          lam q * ψ (P.arc p)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

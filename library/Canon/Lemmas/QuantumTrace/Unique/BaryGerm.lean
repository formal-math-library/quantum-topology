/-
Germs of the arcs of a tangle over an ideal triangle, in barycentric coordinates.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Germs of arcs in barycentric coordinates

The collar normal form of the stated tangles of a triangle (`Skein.exists_isCollared`) is proved
on the germs of the arcs of a tangle (`Skein.KRel.IsTangleGerm`), read in the barycentric
coordinates of the triangle: a point of the thickened triangle is a pair of a point of the plane
of barycentric coordinates and a height.  This file fixes the vocabulary of that proof.

## Main definitions

* `Skein.endSign b`: the direction in which the parameter of an arc leaves its end `b`.
* `Skein.IsBaryGerm Z β`: the maps `β j` of the plane are germs of the arcs of a tangle of the
  thickened triangle, in barycentric coordinates, off the closed set `Z`.
* `Skein.IsBaryGermFamily Z B`: a smooth family of such germs.
* `Skein.IsTransverseEnds β`, `Skein.IsUniformEnds β c η`, `Skein.IsVerticalEnds β η`,
  `Skein.IsCollaredGerm β`: the normal forms of the germs near their ends, in the order in which
  they are reached.
* `Skein.baryCo pl`, `Skein.baryUnco par`: the barycentric coordinates of a thickened surface
  with plane coordinates `par`, `pl`, and their inverse.
* `Skein.IsTrianglePlane par pl`: the maps `par`, `pl` are plane coordinates of the surface on
  the plane triangle without its vertices, and the three sides are the connected components of
  the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {m : ℕ}

/-- The direction in which the parameter of an arc leaves its end `b`: `1` at the end `t = 0`
and `-1` at the end `t = 1`. -/
def endSign (b : Bool) : ℝ := bif b then -1 else 1

/-- The maps `β j` of the plane into the product of the plane of barycentric coordinates with
the line of heights are *germs of the arcs of a tangle of the thickened ideal triangle*, off the
set `Z`: they are smooth, for `0 ≤ t ≤ 1` the transversals `s ↦ β j (t, s)` lie over the ideal
triangle, over its sides exactly for `t = 0` and `t = 1`, the differential is injective along the
cores `t ↦ β j (t, 0)`, the cores are embedded, pairwise disjoint and do not meet `Z`, the two
end transversals are vertical and run through upwards, and two different ends over one side
have different heights. -/
structure IsBaryGerm (Z : Set ((Fin 3 → ℝ) × ℝ)) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) :
    Prop where
  /-- The maps are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (β j)
  /-- The transversals lie over the ideal triangle. -/
  mem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (β j (t, s)).1 ∈ Surface.idealTriangle
  /-- A transversal lies over the open triangle exactly when it is not one of the two ends. -/
  pos_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (∀ i, 0 < (β j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1
  /-- The differential is injective along the cores. -/
  injective_fderiv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ (β j) (t, 0))
  /-- The cores are embedded and pairwise disjoint. -/
  injective : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    β j (t, 0) = β j' (t', 0) → j = j' ∧ t = t'
  /-- The cores do not meet `Z`. -/
  notMem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, β j (t, 0) ∉ Z
  /-- The end transversals are vertical. -/
  end_vertical : ∀ j b s, (β j (endParam b, s)).1 = (β j (endParam b, 0)).1
  /-- The end transversals are run through upwards. -/
  end_upward : ∀ j b, 0 < deriv (fun s => (β j (endParam b, s)).2) 0
  /-- Two different ends over one side have different heights. -/
  end_height : ∀ j b j' b' (k : Fin 3), (β j (endParam b, 0)).1 (k + 2) = 0 →
    (β j' (endParam b', 0)).1 (k + 2) = 0 →
    (β j (endParam b, 0)).2 = (β j' (endParam b', 0)).2 → j = j' ∧ b = b'

/-- The maps `B u j` form a *smooth family of germs of arcs* in barycentric coordinates, off the
set `Z`: they are jointly smooth in the time `u` and the point of the plane, and germs for every
time in `[0, 1]`. -/
def IsBaryGermFamily (Z : Set ((Fin 3 → ℝ) × ℝ))
    (B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B q.1 j q.2) ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsBaryGerm Z (B u)

/-- The cores of the germs `β j` leave the sides of the triangle *transversally*: at each end,
the barycentric coordinate which vanishes at the end point has a nonzero derivative along the
core, positive in the direction of the arc. -/
def IsTransverseEnds (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) : Prop :=
  ∀ j b (k : Fin 3), (β j (endParam b, 0)).1 (k + 2) = 0 →
    0 < endSign b * deriv (fun t => (β j (t, 0)).1 (k + 2)) (endParam b)

/-- The cores of the germs `β j` leave the sides of the triangle *at constant speed*: for the
parameters within `η` of the end `b` of the arc `j`, the barycentric coordinate which vanishes
at the end point is `c j b` times the distance of the parameter from the end. -/
def IsUniformEnds (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (c : Fin m → Bool → ℝ) (η : ℝ) :
    Prop :=
  0 < η ∧ (∀ j b, 0 < c j b) ∧ ∀ j b (k : Fin 3), (β j (endParam b, 0)).1 (k + 2) = 0 →
    ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ η →
      (β j (t, 0)).1 (k + 2) = c j b * |t - endParam b|

/-- The transversals of the germs `β j` at the parameters within `η` of the ends are *vertical
lines*, run through at unit speed. -/
def IsVerticalEnds (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (η : ℝ) : Prop :=
  ∀ j b, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ η →
    ∀ s, β j (t, s) = ((β j (t, 0)).1, (β j (t, 0)).2 + s)

/-- The germs `β j` are *collared*: near each of its two ends a germ is the vertical band of
constant height over a collar line of a side of the triangle, run at constant speed, and
different ends lie on different collar lines. -/
def IsCollaredGerm (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) : Prop :=
  ∃ (k : Fin m → Bool → Fin 3) (ξ c h₀ : Fin m → Bool → ℝ) (δ : ℝ), 0 < δ ∧
    (∀ j b, 0 < c j b ∧ c j b * δ < ξ j b ∧ ξ j b < 1) ∧
    (∀ j b j' b', k j b = k j' b' → ξ j b = ξ j' b' → j = j' ∧ b = b') ∧
    ∀ j b, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ δ → ∀ s,
      β j (t, s) = (Surface.collarPoint (k j b) (ξ j b) (c j b * |t - endParam b|), h₀ j b + s)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The barycentric coordinates and the height of a point of the thickened surface with the
plane coordinates `pl`. -/
def baryCo (pl : S → EuclideanSpace ℝ (Fin 2)) (q : S × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (Surface.planeToTriangle (pl q.1), q.2)

/-- The point of the thickened surface with given barycentric coordinates and height, for the
parametrisation `par` of the surface by the plane. -/
def baryUnco (par : EuclideanSpace ℝ (Fin 2) → S) (y : (Fin 3 → ℝ) × ℝ) : S × ℝ :=
  (par (Surface.triangleToPlane y.1), y.2)

/-- The maps `par` and `pl` are *plane coordinates of the surface on the plane triangle without
its vertices*: they are global plane coordinates in the sense of `Skein.IsPlaneCoordinates`,
the interior points having their coordinates in the open triangle, and two boundary points lie
in one connected component of the boundary exactly when they lie on one side. -/
structure IsTrianglePlane (par : EuclideanSpace ℝ (Fin 2) → S)
    (pl : S → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The maps are global plane coordinates on the triangle without its vertices. -/
  coords : IsPlaneCoordinates Surface.openPlaneTriangle
    (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) par pl
  /-- The sides are the connected components of the boundary. -/
  component_eq_iff : ∀ y ∈ (𝓡∂ 2).boundary S, ∀ y' ∈ (𝓡∂ 2).boundary S,
    (connectedComponentIn ((𝓡∂ 2).boundary S) y = connectedComponentIn ((𝓡∂ 2).boundary S) y' ↔
      ∃ k : Fin 3, Surface.planeToTriangle (pl y) (k + 2) = 0 ∧
        Surface.planeToTriangle (pl y') (k + 2) = 0)

end Skein

import Canon.Other.Proofs.FiniteType.SurfaceCylinder
import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# String links in a thickened surface

A string link in `Σ × [0, 1]` has, for each of finitely many chosen points of the surface, one
arc from the point at height `0` to the same point at height `1`. Two of them are composed by
stacking: each is squeezed into half of the height, the first into the lower half.

## Main definitions

* `Canon.SurfaceStringLink`: string links on given points of the surface;
* `Canon.SurfaceStringLink.IsComposite`: composition, as a relation up to isotopy.
-/

noncomputable section

open scoped Manifold ContDiff
open Topology

namespace Canon

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}

/-- A string link on the points `x i` of a surface `Σ`: a link in `Σ × [0, 1]` of `n` oriented
arcs and no circles, the `i`-th arc running from `(x i, 0)` to `(x i, 1)`.

-/
structure SurfaceStringLink (x : Fin n → S) where
  /-- The arcs, as a link in the cylinder. -/
  toProperLink : ProperLink (surfaceCylinderModel I) (S × unitInterval) 0 n
  /-- Each arc starts at its point at height `0`. -/
  arc_zero : ∀ i, toProperLink.arc i 0 = (x i, 0)
  /-- Each arc ends at the same point at height `1`. -/
  arc_one : ∀ i, toProperLink.arc i 1 = (x i, 1)

namespace SurfaceStringLink

variable {I} {x : Fin n → S}

/-- String links are equivalent when they are isotopic relative to their end points.
-/
def IsIsotopic (γ γ' : SurfaceStringLink I x) : Prop :=
  γ.toProperLink.IsIsotopic γ'.toProperLink

/-- The trivial string link: each arc is the straight one over its point, with height as
parameter. -/
def IsTrivial (γ : SurfaceStringLink I x) : Prop :=
  ∀ i, Set.EqOn (γ.toProperLink.arc i) (fun t => (x i, Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1)

/-- Near both ends each arc is straight over its point, with height as parameter. -/
def IsStraightNearEnds (γ : SurfaceStringLink I x) : Prop :=
  ∀ i, (∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      γ.toProperLink.arc i t = (x i, Set.projIcc 0 1 zero_le_one t)) ∧
    ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] 1,
      γ.toProperLink.arc i t = (x i, Set.projIcc 0 1 zero_le_one t)

/-- The embedding `(p, t) ↦ (p, t / 2)` of the cylinder onto its lower half. -/
def lowerHalf (p : S × unitInterval) : S × unitInterval :=
  (p.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) / 2))

/-- The embedding `(p, t) ↦ (p, (1 + t) / 2)` of the cylinder onto its upper half. -/
def upperHalf (p : S × unitInterval) : S × unitInterval :=
  (p.1, Set.projIcc 0 1 zero_le_one ((1 + (p.2 : ℝ)) / 2))

/-- `γ''` is the composition `γ γ'`: up to isotopy each of its arcs is that of `γ` squeezed into
the lower half of the height followed by that of `γ'` squeezed into the upper half.

-/
def IsComposite (γ γ' γ'' : SurfaceStringLink I x) : Prop :=
  ∃ g g' g'' : SurfaceStringLink I x, γ.IsIsotopic g ∧ γ'.IsIsotopic g' ∧ γ''.IsIsotopic g'' ∧
    g.IsStraightNearEnds ∧ g'.IsStraightNearEnds ∧
    ∀ i, g''.toProperLink.arc i '' Set.Icc 0 1 =
      lowerHalf '' (g.toProperLink.arc i '' Set.Icc 0 1) ∪
        upperHalf '' (g'.toProperLink.arc i '' Set.Icc 0 1)

end SurfaceStringLink

end Canon

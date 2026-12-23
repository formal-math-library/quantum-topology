import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Skein.Interval

/-!
# Links in a thickened surface and their diagrams

A link in `S × (0, 1)`, for a closed oriented surface `S`, is given by finitely many smooth closed
curves with disjoint simple images. When its projection to `S` is in general position it has a
Gauss diagram, the upper strand at a double point being the one of larger height.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The thickening `S × (0, 1)` of a closed oriented surface. -/
abbrev ThickenedSurface (S : ClosedOrientedManifold 2) : Type := S.carrier × openUnitInterval

/-- The model with corners of a thickened surface. -/
abbrev thickenedModel :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) :=
  (𝓡 2).prod 𝓘(ℝ)

/-- The conditions on the components of a link in a thickened surface: each is smooth, of period
one and nowhere stationary, and together they are injective modulo the period.
-/
structure IsSurfaceLinkFamily {S : ClosedOrientedManifold 2} {n : ℕ}
    (γ : Fin n → ℝ → ThickenedSurface S) : Prop where
  smooth : ∀ i, ContMDiff 𝓘(ℝ) thickenedModel ∞ (γ i)
  periodic : ∀ i, Function.Periodic (γ i) 1
  velocity_ne_zero : ∀ i t, curveVelocity thickenedModel (γ i) t ≠ 0
  eq_imp : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k

/-- An oriented link in the thickened surface `S × I`: finitely many, possibly no, disjoint
smoothly embedded oriented circles in the interior.

-/
structure SurfaceLink (S : ClosedOrientedManifold 2) where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components, as curves of period one. -/
  curve : Fin numComponents → ℝ → ThickenedSurface S
  isFamily : IsSurfaceLinkFamily curve

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- The projection of a component to the surface. -/
def shadow (i : Fin L.numComponents) (t : ℝ) : S.carrier := (L.curve i t).1

/-- The height of a point of a component. -/
def height (i : Fin L.numComponents) (t : ℝ) : ℝ := (L.curve i t).2

/-- The velocity of the projection, as a vector of the model plane. -/
def shadowVelocity (i : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  curveVelocity (𝓡 2) (L.shadow i) t

/-- The part of the surface under the link. -/
def shadowImage : Set S.carrier := ⋃ i, Set.range (L.shadow i)

/-- Isotopy of oriented links with unnumbered components inside `S × I`: a smooth family of links
leads from one to the other, each component keeping its direction.

-/
def IsIsotopic (L L' : SurfaceLink S) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (h : Fin L.numComponents → CircleReparam)
    (Φ : Fin L.numComponents → ℝ × ℝ → ThickenedSurface S),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ (Φ i)) ∧
    (∀ s, IsSurfaceLinkFamily fun i t => Φ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = L.curve i t) ∧
    ∀ i t, Φ i (1, t) = L'.curve (e i) ((h i).toFun t)

/-- A parameter in `[0, 1)` whose projection is shared with another parameter. -/
def IsDoublePoint (p : Fin L.numComponents × ℝ) : Prop :=
  ∃ q : Fin L.numComponents × ℝ, q.2 ∈ Set.Ico (0 : ℝ) 1 ∧
    ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) ∧ L.shadow q.1 q.2 = L.shadow p.1 p.2

/-- A regular projection of a link onto the surface: the projected curves are immersed, no point
is covered more than twice and every double point is transversal.

-/
structure IsGeneric : Prop where
  immersed : ∀ i t, L.shadowVelocity i t ≠ 0
  double : ∀ p q r : Fin L.numComponents × ℝ,
    p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 → r.2 ∈ Set.Ico (0 : ℝ) 1 →
    L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.shadow p.1 p.2 = L.shadow r.1 r.2 →
    p = q ∨ p = r ∨ q = r
  transverse : ∀ p q : Fin L.numComponents × ℝ,
    p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 → p ≠ q →
    L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    LinearIndependent ℝ ![L.shadowVelocity p.1 p.2, L.shadowVelocity q.1 q.2]

end SurfaceLink

/-- The frame of two vectors of the plane, indexed by its dimension. -/
def planeFrame (u v : EuclideanSpace ℝ (Fin 2)) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
  fun k => ![u, v] (Fin.cast finrank_euclideanSpace_fin k)

/-- `G` is the Gauss diagram of the regular projection of the link onto its oriented surface: the
two visits of each arrow can be placed on the link so that they are exactly the double points,
the tail higher, each end leading to the next one met along the component, the signs being those
of the crossings, and the empty circles counting the components without crossings.

-/
def GaussDiagram.IsGaussDiagramOf (G : GaussDiagram) {S : ClosedOrientedManifold 2}
    (L : SurfaceLink S) : Prop :=
  L.IsGeneric ∧ ∃ visit : Fin G.numArrows × Bool → Fin L.numComponents × ℝ,
    Function.Injective visit ∧
    (∀ p, p ∈ Set.range visit ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p) ∧
    (∀ a, L.shadow (visit (a, true)).1 (visit (a, true)).2 =
        L.shadow (visit (a, false)).1 (visit (a, false)).2 ∧
      L.height (visit (a, false)).1 (visit (a, false)).2 <
        L.height (visit (a, true)).1 (visit (a, true)).2 ∧
      (G.isPositive a = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (visit (a, true)).1 (visit (a, true)).2))
        (planeFrame (L.shadowVelocity (visit (a, true)).1 (visit (a, true)).2)
          (L.shadowVelocity (visit (a, false)).1 (visit (a, false)).2)))) ∧
    (∀ x, (visit (G.next x)).1 = (visit x).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (visit x).2 + δ = (visit (G.next x)).2 + k) ∧
        ∀ u ∈ Set.Ioo (visit x).2 ((visit x).2 + δ), ¬ L.IsDoublePoint ((visit x).1, u)) ∧
    G.numEmptyCircles = Nat.card {i : Fin L.numComponents // ∀ x, (visit x).1 ≠ i}

end Canon

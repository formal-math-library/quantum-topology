/-
Charts of the cone on a tetrahedron in the sphere, and maps between such cones.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays
import Canon.Lemmas.WebFoams.Atlas.Chart

/-!
# Charts of the cone on a tetrahedron

A foam has tetrahedral points, at which it looks like the cone on four points of the sphere joined
by six arcs.  A bifold chart there is a map of `ℝ⁴` onto space-time whose fibres are the orbits of
the even sign changes.  Across the four seams it is the corner map in linear coordinates.  The maps
of one cone onto another that have this form across the seams carry charts to charts.

## Main definitions

* `WebFoams.IsFuture`: Lorentz maps that keep the future.
* `WebFoams.IsNormalFrame`: orthonormal frames across a ray.
* `WebFoams.IsConeChart`: charts of the cone on a tetrahedron.
* `WebFoams.IsConeMap`: maps of one such cone onto another.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- The linear map `L` keeps the Lorentz form and the future. -/
def IsFuture (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) : Prop :=
  (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧ ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1

/-- The linear map `A` is an isometry onto the vectors of space-time at right angles to `v`. -/
def IsNormalFrame (v : Space) (A : E3 →ₗ[ℝ] SpaceTime) : Prop :=
  ∀ y, ⟪v, (A y).2⟫ = 0 ∧ (A y).1 ^ 2 + ‖(A y).2‖ ^ 2 = ‖y‖ ^ 2

/-- The map `q` is the quotient of `ℝ⁴` by the even sign changes, homogeneous of degree two, with
the cone on the points `v` and the arcs between them as its singular set.  It is in normal
coordinates along the facets and is the corner map in linear coordinates across the seams. -/
structure IsConeChart (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space)
    (q : Coord 4 → SpaceTime) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous q
  /-- It is onto. -/
  surjective : Function.Surjective q
  /-- It is homogeneous of degree two. -/
  smul : ∀ r : ℝ, 0 ≤ r → ∀ x, q (r • x) = r ^ 2 • q x
  /-- Its fibres are the orbits. -/
  eq_iff : ∀ x y, q x = q y ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 4)), y = signAct s x
  /-- The singular points lie over the cone. -/
  mem_iff : ∀ x, q x ∈ tetrahedralModel v mid ↔ ¬ IsFree (Finset.univ : Finset (Fin 4)) x
  /-- At free points it is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x, IsFree (Finset.univ : Finset (Fin 4)) x →
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, SpaceTime) ∞ q x
  /-- Along the facets it is in normal coordinates. -/
  isNormalAt : ∀ x (J : Finset (Fin 4)), J = ({k | x k = 0} : Finset (Fin 4)) → J.card = 2 →
    IsNormalAt 𝓘(ℝ, SpaceTime) J q x
  /-- Across the seams it is the corner map. -/
  seam : ∀ i, ∃ (k : Fin 4) (c : ℝ) (φ : E3 → Coord 4) (A : E3 →ₗ[ℝ] SpaceTime)
    (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)), φ 0 = c • EuclideanSpace.single k 1 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, Coord 4) ∞ (fun p : ℝ × E3 => p.1 • φ p.2) (1, 0) ∧
      IsNormalFrame (v i) A ∧ IsFuture L ∧
      ∀ᶠ y in 𝓝 0, q (φ y) = (0, v i) + A (radial L (corner y))

/-- The map `G` carries the cone on the tetrahedron `v` to the cone on the tetrahedron `v'`.  It is
homogeneous, a local diffeomorphism off the four rays, and the radial extension of a Lorentz map
across them. -/
structure IsConeMap (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) (v' : Fin 4 → Space)
    (mid' : Fin 4 → Fin 4 → Space) (G : SpaceTime → SpaceTime) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous G
  /-- It is bijective. -/
  bijective : Function.Bijective G
  /-- It is homogeneous. -/
  smul : ∀ r : ℝ, 0 ≤ r → ∀ p, G (r • p) = r • G p
  /-- It carries one cone onto the other. -/
  mem_iff : ∀ p, G p ∈ tetrahedralModel v' mid' ↔ p ∈ tetrahedralModel v mid
  /-- Off the rays it is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p : SpaceTime, (∀ i, ∀ r : ℝ, 0 ≤ r → p ≠ (0, r • v i)) →
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ G p
  /-- Across the rays it is the radial extension of a Lorentz map. -/
  seam : ∀ i, ∃ (A A' : E3 →ₗ[ℝ] SpaceTime) (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)),
    IsNormalFrame (v i) A ∧ IsNormalFrame (v' i) A' ∧ IsFuture L ∧
      ∀ᶠ y in 𝓝 0, G ((0, v i) + A y) = (0, v' i) + A' (radial L y)

end WebFoams

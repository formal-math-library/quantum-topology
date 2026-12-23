/-
Immersed discs and framed immersed spheres in a smooth 4-manifold.
-/
import Canon.Manifold.Intersection
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Immersed discs and framed immersed spheres in a 4-manifold

Let `M` be a smooth 4-manifold with boundary.  A disc in `M` is a map of the plane of which only
the values on the closed unit disc `D` matter.  A generic immersion of the disc is smooth with
injective differential on `D`, sends exactly the unit circle to `∂M`, meets `∂M` transversely,
is injective on the circle and has only transverse double points.  A normal thickening of such
a disc extends it to `D × ℝ²` by local diffeomorphisms, respecting the boundaries.

A framed immersed sphere is an immersion of `S² × ℝ²` in the interior of `M` with generic core.
Moving the core along a small vector `v` of `ℝ²` gives its pushoff, and through the pushoffs
intersection numbers are defined also for a sphere with itself.

## Main definitions

* `Manifold.IsGenericDiscImmersion f`: `f` is a generic immersion of the disc.
* `Manifold.IsNormalThickening f F`: `F` is a normal thickening of the disc `f`.
* `Manifold.FramedImmersedSphere M`: the framed immersed spheres of `M`.
* `Manifold.FramedImmersedSphere.HasIntersectionNumber`: the algebraic intersection number of a
  surface with a framed immersed sphere.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

section DoublePoints

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA)
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- On the set `s` the map `f` has only transverse double points: no point of `M` has more than
two preimages in `s`, and at two preimages of one point the images of the two differentials span
the tangent space of `M`. -/
def HasTransverseDoublePointsOn (f : A → M) (s : Set A) : Prop :=
  (∀ p, (s ∩ f ⁻¹' {p}).encard ≤ 2) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Surjective (sumDeriv IA IA (𝓡∂ 4) f f x y)

end DoublePoints

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The map `f` is a generic immersion of the closed unit disc in the 4-manifold `M` with
boundary: it is smooth with injective differential on the disc, exactly the points of the unit
circle go to the boundary of `M`, where the disc is transverse to it, the circle is embedded,
and the open disc has only transverse double points.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Powell–Ray–Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 3 (generic immersion); Section 1.2 (framed); Singh, Distances between
surfaces in 4-manifolds, arXiv:1905.00763, Definition 2.9; Ray, Direct and indirect constructions of
locally flat surfaces in 4-manifolds, arXiv:2412.18423)
Convention: `f` is defined on the plane and only its values on the closed disc matter; a tangent vector is transverse to the boundary when its coordinate of index 0 in the preferred chart is nonzero, this coordinate cutting out the boundary. -/
structure IsGenericDiscImmersion [IsManifold (𝓡∂ 4) ∞ M]
    (f : EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The map is smooth on the closed disc. -/
  contMDiffOn : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f (Metric.closedBall 0 1)
  /-- The differential is injective at every point of the closed disc. -/
  injective_mfderivWithin : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Injective (mfderivWithin (𝓡 2) (𝓡∂ 4) f (Metric.closedBall 0 1) x)
  /-- Exactly the points of the circle go to the boundary. -/
  mem_boundary_iff : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    f x ∈ (𝓡∂ 4).boundary M ↔ x ∈ Metric.sphere 0 1
  /-- At the circle the disc is transverse to the boundary. -/
  transverse_boundary : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∃ v, (show EuclideanSpace ℝ (Fin 4) from
      mfderivWithin (𝓡 2) (𝓡∂ 4) f (Metric.closedBall 0 1) x v) 0 ≠ 0
  /-- The boundary circle is embedded. -/
  injOn_sphere : InjOn f (Metric.sphere 0 1)
  /-- The open disc has only transverse double points. -/
  doublePoints : HasTransverseDoublePointsOn (𝓡 2) f (Metric.ball 0 1)

/-- `F` is a normal thickening of the disc `f`: a smooth extension of `f` to the product of the
closed disc and the plane whose differential is bijective at every point and which sends exactly
the product of the circle and the plane to the boundary of `M`.  It is an immersed tubular
neighbourhood of the disc, and restricts over the circle to one of the boundary curve in `∂M`.

See more: standard textbooks
Convention: `F` is defined on the product of two planes and only its values over the closed disc matter. -/
structure IsNormalThickening [IsManifold (𝓡∂ 4) ∞ M] (f : EuclideanSpace ℝ (Fin 2) → M)
    (F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The thickening is smooth over the closed disc. -/
  contMDiffOn :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (Metric.closedBall 0 1 ×ˢ univ)
  /-- The differential is bijective over the closed disc. -/
  bijective_mfderivWithin : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ v : EuclideanSpace ℝ (Fin 2), Bijective
      (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (Metric.closedBall 0 1 ×ˢ univ) (x, v))
  /-- The core is the disc. -/
  apply_zero : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F (x, 0) = f x
  /-- Exactly the points over the circle go to the boundary. -/
  mem_boundary_iff : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ v : EuclideanSpace ℝ (Fin 2), F (x, v) ∈ (𝓡∂ 4).boundary M ↔ x ∈ Metric.sphere 0 1

variable (M)

/-- A framed immersed sphere in the 4-manifold `M`: an immersion of `S² × ℝ²` in the interior
of `M` whose core, the restriction to `S² × 0`, has only transverse double points.  It is the
same as a generically immersed sphere together with a trivialisation of its normal bundle,
thickened to a neighbourhood.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Powell–Ray–Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 3 (generic immersion); Section 1.2 (framed); Singh, Distances between
surfaces in 4-manifolds, arXiv:1905.00763, Definition 2.9; Ray, Direct and indirect constructions of
locally flat surfaces in 4-manifolds, arXiv:2412.18423)
Convention: the fibre of the immersed tubular neighbourhood is the plane, as an open disc. -/
structure FramedImmersedSphere [IsManifold (𝓡∂ 4) ∞ M] where
  /-- The immersion of `S² × ℝ²`. -/
  toFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M
  /-- It is smooth. -/
  contMDiff : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ toFun
  /-- Its differential is bijective. -/
  bijective_mfderiv : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) toFun p)
  /-- It lands in the interior of `M`. -/
  mem_interior : ∀ p, toFun p ∈ (𝓡∂ 4).interior M
  /-- The core has only transverse double points. -/
  doublePoints : HasTransverseDoublePointsOn (𝓡 2) (fun x => toFun (x, 0)) univ

namespace FramedImmersedSphere

variable {M}

/-- The pushoff of a framed immersed sphere along the vector `v` of the fibre. -/
def pushoff (g : FramedImmersedSphere M) (v : EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M :=
  fun x => g.toFun (x, v)

/-- The core of a framed immersed sphere: the immersed sphere underlying it, the restriction of
the immersion to `S² × 0`.

See more: standard textbooks -/
def core (g : FramedImmersedSphere M) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M :=
  g.pushoff 0

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]

/-- The algebraic intersection number `λ(f, g)` of the oriented surface `f` with the framed
immersed sphere `g` in the oriented 4-manifold `M` is `k`: for every small nonzero vector `v`
the pushoff of `g` along `v` is transverse to `f` and has with it intersection number `k`.
For a compact `f` transverse to the core this is the signed count of the common points of the two;
for `f` the core of `g` itself it is the intersection number of the sphere with a parallel copy.

See more: cot-knot-concordance-whitney p.51
Convention: the case `N = π₁(X)` of the source, so `λ` is an integer, read on small framing pushoffs so that it covers a sphere with itself; `S²` is oriented as the boundary of the ball, `f` comes first; meant for surfaces; no value unless `f` is transverse to all small pushoffs. -/
def HasIntersectionNumber (g : FramedImmersedSphere M) (o : Orientation (𝓡∂ 4) M)
    (oA : Orientation IA A) (f : A → M) (k : ℤ) : Prop :=
  ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
    Transverse IA (𝓡 2) (𝓡∂ 4) f (g.pushoff v) ∧
      intersectionNumber oA (sphereOrientation 2) o f (g.pushoff v) = k

end FramedImmersedSphere

end Manifold

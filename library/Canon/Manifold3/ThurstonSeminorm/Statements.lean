/-
Thurston's theorems on the Thurston norm: seminorm, polyhedral ball and fibred faces.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Manifold.Orientation
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.RealClass
import Canon.Manifold3.RealLefschetzDual
import Canon.Manifold3.SmoothlyFibred
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Manifold3.ThurstonSeminorm
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Thurston norm and fibred faces: statements

Throughout, `N` is a compact, connected, oriented 3-manifold with or without boundary, given as a
smooth manifold modelled on the half-space, and `x₀` is a base point.  Neither irreducibility nor
toral boundary is assumed, so irreducible manifolds with empty or toral boundary are a special
case of each statement.  A class of `H¹(N; ℤ)` is an element of `Manifold3.IntegralFirstCohomology N x₀`, a homomorphism
`π₁(N, x₀) → ℤ`, its norm is
`Manifold3.thurstonNormOfHom`, the least complexity of a compact orientable surface dual to it,
and `H¹(N; ℝ)` is `Manifold3.RealFirstCohomology N x₀`.

A surface dual to a class is a regular level set of a map to the circle inducing the class; by the
Pontryagin–Thom construction these are the properly embedded surfaces whose fundamental classes
are Poincaré–Lefschetz dual to it.

* `Manifold3.existsUnique_thurstonSeminorm`: the norm extends to a unique seminorm on `H¹(N; ℝ)`,
  whose null space is spanned by integral classes.
* `Manifold3.thurstonNormBall_rational_polyhedron`: the norm is the largest absolute value of
  finitely many integral homology classes.
* `Manifold3.fibred_mem_openCone_topDimensionalFace`: a fibred class lies over a top-dimensional
  face.
* `Manifold3.fibredFaces_thurstonNormBall`: the fibred classes are the integral points of the
  cones over the fibred faces.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **The Thurston seminorm** (Thurston).  Every integral class of a compact, connected, oriented
3-manifold, with or without boundary, has a dual compact orientable surface, so that its norm
`x(φ)` is finite, and

* `x(nφ) = |n| x(φ)` and `x(φ + ψ) ≤ x(φ) + x(ψ)` on integral classes;
* `H¹(N; ℤ)` is a full lattice in `H¹(N; ℝ)`: it embeds as the integral span of a real basis;
* there is exactly one seminorm on `H¹(N; ℝ)` that agrees with `x` on integral classes; it is
  linear along every ray from the origin;
* its null space is spanned by the integral classes of norm `0`, those with a dual surface all of
  whose components have non-negative Euler characteristic;
* cap product with the fundamental class is an isomorphism of `H¹(N; ℝ)` with `H₂(N, ∂N; ℝ)`,
  and it carries this seminorm to a seminorm on `H₂(N, ∂N; ℝ)`.

Catalogue: qt-thm-w-thurston-seminorm-on-real-first-cohomology
Convention: irreducibility, toral boundary not needed, omitted; `H¹(N; ℤ)` is `IntegralFirstCohomology`, multiplicative: `nφ` is `φ ^ n`, `φ + ψ` is `φ * ψ`; a surface dual to φ is a two-sided regular level set of a circle map inducing φ, the Pontryagin–Thom form of class Poincaré–Lefschetz dual to φ.
First proved or stated (we believe): Thurston (1986), A norm for the homology of 3-manifolds. -/
theorem existsUnique_thurstonSeminorm
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    (∀ φ : IntegralFirstCohomology N x₀, thurstonNormOfHom φ ≠ ⊤) ∧
    (∀ (n : ℤ) (φ ψ : IntegralFirstCohomology N x₀),
      thurstonNormOfHom (φ ^ n) = n.natAbs * thurstonNormOfHom φ ∧
        thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) ∧
    (Function.Injective (fun φ : IntegralFirstCohomology N x₀ => realClass φ) ∧
      ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀)),
        Set.range (fun φ : IntegralFirstCohomology N x₀ => realClass φ) =
          Submodule.span ℤ (Set.range b)) ∧
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ (t : ℝ) (v : RealFirstCohomology N x₀), 0 ≤ t → p (t • v) = t * p v) ∧
      p ⁻¹' {0} = Submodule.span ℝ ((fun φ : IntegralFirstCohomology N x₀ => realClass φ) ''
        {φ | thurstonNormOfHom φ = 0}) ∧
      ∃ D : RealFirstCohomology N x₀ ≃ₗ[ℝ]
          AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
            (Set.subset_univ _) 2,
        (∀ v z, IsRealLefschetzDual o v z ↔ D v = z) ∧
          ∃ q : Seminorm ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N)
            ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2), ∀ v, q (D v) = p v := sorry

/-- **The Thurston norm ball is a rational polyhedron** (Thurston).  For a compact, connected,
orientable 3-manifold, with or without boundary, there is a finite nonempty set
`S` of classes in the image of `H₁(N; ℤ)` in `H₁(N; ℝ)` with `x(φ) = max |⟨φ, β⟩|`, `β ∈ S`, for
every integral class `φ`.  The function `v ↦ max |⟨v, β⟩|` is then the one seminorm on `H¹(N; ℝ)`
that extends `x`; its unit ball is convex and is cut out by the inequalities `|⟨v, β⟩| ≤ 1`,
whose coefficients are integral on the lattice of integral classes; and the dual unit ball is the
convex hull of the classes `±β`, with all vertices integral.

Catalogue: qt-thm-w-thurston-norm-ball-is-a-rational-polyhedron
Convention: stated without irreducibility or toral boundary, which it does not need; the vertices of a polytope are its extreme points, and integral coefficients mean functionals with integer values on every integral class.
First proved or stated (we believe): Thurston (1986), A norm for the homology of 3-manifolds. -/
theorem thurstonNormBall_rational_polyhedron
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ (S : Finset (RealFirstHomology N x₀)) (hS : S.Nonempty),
      (∀ β ∈ S, β ∈ integralLattice N x₀) ∧
      (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        (m : ℝ) = S.sup' hS fun β => |kroneckerPairing (realClass φ) β|) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology N x₀),
        (∀ v, p v = S.sup' hS fun β => |kroneckerPairing v β|) ∧
        IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
        p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} ∧
        Convex ℝ (p.closedBall 0 1) ∧
        (∀ β ∈ S, ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          ∃ c : ℤ, kroneckerPairing (realClass φ) β = c) ∧
        dualUnitBall p = convexHull ℝ
          ((S : Set (RealFirstHomology N x₀)) ∪
            (fun β => -β) '' (S : Set (RealFirstHomology N x₀))) ∧
        Set.extremePoints ℝ (dualUnitBall p) ⊆ integralLattice N x₀ := sorry

/-- **Fibred classes lie over top-dimensional faces** (Thurston).  Let `x` be the Thurston
seminorm of a compact, connected, oriented 3-manifold, with or without boundary,
`B` its unit ball, which is closed and convex, and `φ` a fibred integral class.  Then `x` is
identically zero, or `φ` lies in the open cone over a top-dimensional face of `B`.

Catalogue: qt-thm-w-fibred-integral-classes-lie-over-top-dimensional
Convention: stated without irreducibility or toral boundary, which it does not need; the generator of `H¹(S¹; ℤ)` is the counterclockwise one, the other giving the negative class, fibred with it; closedness refers to the module topology.
First proved or stated (we believe): Thurston (1986), A norm for the homology of 3-manifolds. -/
theorem fibred_mem_openCone_topDimensionalFace
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      Convex ℝ (p.closedBall 0 1) ∧
      @IsClosed _ (moduleTopology ℝ (RealFirstCohomology N x₀)) (p.closedBall 0 1) ∧
      ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, IsSmoothlyFibred φ →
        p = 0 ∨ ∃ F : Set (RealFirstCohomology N x₀),
          p.IsTopDimensionalFace F ∧ realClass φ ∈ Seminorm.openConeOver F := sorry

/-- **Fibred faces of the Thurston norm ball** (Thurston).  Let `x` be the Thurston seminorm of a
compact, connected, orientable 3-manifold, with or without boundary.  If some
fibred class lies in the open cone over a top-dimensional face of its unit ball, so that the face
is fibred, then every integral class in that cone is fibred; and when `x` is not identically zero,
an integral class is fibred exactly when it lies in the open cone over a fibred face.

Catalogue: qt-thm-w-fibred-faces-of-the-thurston-norm-ball
Convention: stated without irreducibility or toral boundary, which it does not need; fibred means induced by a smooth locally trivial bundle over the circle, fibres possibly disconnected; the generator of `H¹(S¹; ℤ)` is the counterclockwise one.
First proved or stated (we believe): Thurston (1986), A norm for the homology of 3-manifolds. -/
theorem fibredFaces_thurstonNormBall
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ F : Set (RealFirstCohomology N x₀), IsFibredFace p F →
        ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          realClass φ ∈ Seminorm.openConeOver F → IsSmoothlyFibred φ) ∧
      (p ≠ 0 → ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
        IsSmoothlyFibred φ ↔ ∃ F : Set (RealFirstCohomology N x₀),
          IsFibredFace p F ∧ realClass φ ∈ Seminorm.openConeOver F) := sorry

end Manifold3

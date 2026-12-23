/-
The Thurston seminorm on real first cohomology, its dual ball and fibred faces.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Manifold.Orientation
import Canon.Manifold3.RealClass
import Canon.Manifold3.SmoothlyFibred
import Canon.Manifold3.ThurstonNormOfHom

/-!
# The Thurston seminorm

Thurston showed that for a compact oriented irreducible 3-manifold with empty or toral boundary
the norm of integral classes is the restriction of a unique seminorm on `H¹(N; ℝ)`, that the unit
ball of this seminorm is a rational polyhedron, and that the fibred classes fill the open cones
over some of its top-dimensional faces.  This file names the objects of these theorems.

## Main definitions

* `Manifold3.IsThurstonSeminorm p`: the seminorm `p` agrees with the Thurston norm on integral
  classes.
* `Manifold3.dualUnitBall p`: the dual unit ball of `p` in `H₁(N; ℝ)`.
* `Manifold3.IsFibredFace p F`: a top-dimensional face of the Thurston norm ball with a fibred
  class in the open cone over it.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- The seminorm `p` on `H¹(N; ℝ)` **extends the Thurston norm**: the norm of every integral class
`φ` is a natural number, the least complexity of a surface dual to `φ`, and `p` takes this value
at the image of `φ` in `H¹(N; ℝ)`.  In a compact connected oriented 3-manifold this is the norm of
the source, whose surfaces are properly embedded with a fundamental class that is the
Poincaré–Lefschetz dual of `φ` (`Manifold3.isThurstonSeminorm_iff_forall_dual`).

See more: kitayama-survey-thurston-norm p.5
Convention: false when some integral class has no dual compact orientable surface, which does not happen for the source's compact oriented 3-manifolds. -/
def IsThurstonSeminorm (p : Seminorm ℝ (RealFirstCohomology N x₀)) : Prop :=
  ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
    ∃ m : ℕ, thurstonNormOfHom φ = m ∧ p (realClass φ) = m

/-- The **dual unit ball** of a seminorm `p` on `H¹(N; ℝ)`, the dual Thurston norm ball when `p`
extends the Thurston norm: the classes `β` in `H₁(N; ℝ)` with `⟨v, β⟩ ≤ 1` for every `v` in the
unit ball of `p`. These are the classes that annihilate the null space of `p` and pair to at most
`1` with its unit ball, the unit ball of the dual norm: `Manifold3.mem_dualUnitBall_iff`. The ball
determines the seminorm: if `H₁(N; ℝ)` has finite dimension, `p v` is the largest pairing of `v`
with a class in the ball (`Manifold3.isGreatest_pairing_dualUnitBall`).

See more: kitayama-survey-thurston-norm p.6
Convention: the restriction to the annihilator of the null space of `p` is not written, as every such class pairs to zero with that null space. -/
def dualUnitBall (p : Seminorm ℝ (RealFirstCohomology N x₀)) : Set (RealFirstHomology N x₀) :=
  {β | ∀ v ∈ p.closedBall 0 1, kroneckerPairing v β ≤ 1}

/-- For a compact orientable smooth 3-manifold `N`, the set `F` is a **fibred face** of the
Thurston norm ball, the unit ball of the Thurston seminorm `p`: the seminorm `p` extends the
Thurston norm, `F` is a top-dimensional face of its unit ball, and some smoothly fibred class has
its image in the open cone over `F`.  That these are the faces of the source, whose open cones fill
the set of the classes represented by non-degenerate closed one-forms, is
`FurtherTheorems.FibredClass.isFibredFace_iff_mem`.

See more: afw-3-manifold-groups p.90
Convention: a face is fibred when one integral class in the open cone over it is fibred; that then all are is part of Thurston's theorem, not of the definition; the seminorm is an argument, and for one that does not extend the Thurston norm no face is fibred. -/
def IsFibredFace {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
    (p : Seminorm ℝ (RealFirstCohomology N x₀)) (F : Set (RealFirstCohomology N x₀)) : Prop :=
  IsThurstonSeminorm p ∧ Nonempty (Manifold.Orientation (𝓡∂ 3) N) ∧ p.IsTopDimensionalFace F ∧
    ∃ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      IsSmoothlyFibred φ ∧ realClass φ ∈ Seminorm.openConeOver F

end Manifold3

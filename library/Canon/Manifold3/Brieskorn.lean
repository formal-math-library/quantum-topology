/-
Brieskorn manifolds as links of singularities.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Brieskorn manifolds

For positive integers `p₀, p₁, p₂` the Brieskorn manifold is the intersection of the complex
surface `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0` with the unit sphere of `ℂ³`, a closed 3-manifold oriented as
the link of the singular point of the surface.  For pairwise coprime exponents it is an integral
homology sphere, the Brieskorn homology sphere `Σ(p₀, p₁, p₂)`.

The surface has the orientation of a complex manifold, for which `0 < ω ∧ ω` on every positively
oriented basis, `ω` the imaginary part of the Hermitian product of `ℂ³`; the link has the
orientation of the boundary, outward vector first, and the vector `(zᵢ / pᵢ)` is tangent to the
surface and points out of the unit ball.

## Main definitions

* `Manifold3.brieskornLink p`: the subset of `ℂ³`.
* `Manifold3.IsBrieskornManifold p M o`: `(M, o)` is the Brieskorn manifold of the exponents `p`.
-/

open scoped Manifold ContDiff
open Module

namespace Manifold3

/-- The set of the points of the unit sphere of `ℂ³` on the surface
`z₀^p₀ + z₁^p₁ + z₂^p₂ = 0`. -/
def brieskornLink (p : Fin 3 → ℕ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z | ‖z‖ = 1 ∧ ∑ i, z i ^ p i = 0}

/-- Half the value of `ω ∧ ω` on four vectors of `ℂ³`, `ω` the imaginary part of the Hermitian
product: on a complex plane it is positive exactly on the positively oriented real bases. -/
noncomputable def kahlerSquare (u : Fin 4 → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  (inner ℂ (u 0) (u 1)).im * (inner ℂ (u 2) (u 3)).im -
    (inner ℂ (u 0) (u 2)).im * (inner ℂ (u 1) (u 3)).im +
    (inner ℂ (u 0) (u 3)).im * (inner ℂ (u 1) (u 2)).im

/-- The vector `(zᵢ / pᵢ)` at the point `z` of the surface `∑ zᵢ^pᵢ = 0`: it is tangent to the
surface and has positive real product with `z`, so it points out of the ball about the origin
through `z`. -/
noncomputable def brieskornOutward (p : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => z i / (p i : ℂ)

/-- The map `F` of the oriented 3-manifold `(M, o)` to the link of the exponents `p` carries `o` to
the orientation of the boundary of the part of the surface in the ball: for every point `x` and
every basis `b` of the tangent space in the orientation `o`, the vectors `(F x)ᵢ / pᵢ`, `dF b₀`,
`dF b₁`, `dF b₂` are a positively oriented real basis of the tangent plane of the surface with its
complex orientation. -/
def IsLinkOrientationAlong (p : Fin 3 → ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (F : M → EuclideanSpace ℂ (Fin 3)) (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∀ (x : M) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
    b.orientation = o.toFun x →
      0 < kahlerSquare (Fin.cons (brieskornOutward p (F x)) fun i : Fin 3 =>
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x
          (b (finCongr finrank_euclideanSpace_fin.symm i)))

/-- The oriented 3-manifold `(M, o)` is the Brieskorn manifold of the exponents `p = (p₀, p₁, p₂)`,
the link of the singularity of `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0` at the origin; for pairwise coprime
exponents this is the Brieskorn homology sphere `Σ(p₀, p₁, p₂)`.

In full: the exponents are positive, and some smooth embedding `F` of `M` into `ℂ³` has as image
the points of the unit sphere on the surface and carries `o` to the orientation of the boundary of
the part of the surface in the ball (`Manifold3.IsLinkOrientationAlong`).

See more: hikami-quantum-invariant-brieskorn p.2
Convention: the orientation, unsaid in the source, is the link's, the boundary of the complex surface in the unit ball with outward vector first; for a zero exponent nothing is a Brieskorn manifold; the manifold is given up to orientation preserving diffeomorphism, by an embedding into `ℂ³`. -/
def IsBrieskornManifold (p : Fin 3 → ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  (∀ i, 1 ≤ p i) ∧ ∃ F : M → EuclideanSpace ℂ (Fin 3),
    Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F ∧
      Set.range F = brieskornLink p ∧ IsLinkOrientationAlong p F o

end Manifold3

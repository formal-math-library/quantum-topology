/-
The configuration space invariant of Kontsevich, Kuperberg and Thurston.
-/
import Canon.Bordism.Basic
import Canon.Jacobi.ConfigurationSeries
import Canon.Manifold.FramingNumber
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold.Propagator
import Canon.Manifold3.RationalHomologySphere
import Canon.RingTheory.GradedCompletionExp
import Mathlib.Data.Real.Basic

/-!
# The configuration space invariant of Kontsevich, Kuperberg and Thurston

For a rational homology sphere `M` with a point at infinity, a framing `τ` of its complement
that is standard at infinity and a propagator `η`, the series
`Z(M, τ, η) = Σ_Γ I(Γ; η)/|Aut Γ| [Γ]` depends on `τ`.  One series `δ`, the framing anomaly,
corrects its logarithm to `log Z(M, τ, η) - (p₁(τ)/4) δ`, the logarithm of the invariant.  The
invariant of the three-sphere is one, so `δ` can be read off a framing of the three-sphere.

## Main definitions

* `Manifold3.IsFramingAnomaly δ`: a framing of the three-sphere with Pontryagin number four has the
  series `exp δ`.
* `Manifold3.correctedSeries δ p Z`: the series with logarithm `log Z - (p/4) δ`.
* `Manifold3.IsKKTValue δ M z`: with the framing anomaly `δ`, some choice for `M` gives the series
  `z`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The series `δ` is the framing anomaly: the logarithm of the series of the configuration space
integrals of a propagator for a framing of the three-sphere with Pontryagin number four. -/
def IsFramingAnomaly (δ : Jacobi.Space.Completed ℝ) : Prop :=
  ∃ M : BordismB.ClosedOrientedManifold 3,
    M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) ∧
    ∃ e r τ η Z, Manifold.IsPropagator M.orientation e r τ η ∧
      Manifold.IsAsymptoticFramingNumber M.orientation e r τ 4 ∧
      Jacobi.Space.IsConfigurationSeries M.orientation η Z ∧
      δ = GradedCompletion.log Z

/-- The series `Z` corrected by `δ` for the Pontryagin number `p`: the series with logarithm
`log Z - (p/4) δ`. -/
def correctedSeries (δ : Jacobi.Space.Completed ℝ) (p : ℝ) (Z : Jacobi.Space.Completed ℝ) :
    Jacobi.Space.Completed ℝ :=
  GradedCompletion.exp (GradedCompletion.log Z - (p / 4) • δ)

/-- The series `z` is a value on the closed oriented three-manifold `M` of the configuration space
invariant of Kontsevich, Kuperberg and Thurston, and `δ` is the framing anomaly: `M` is a rational
homology sphere, and `z` has the logarithm `log Z - (p/4) δ` for some choice of a point at infinity
of `M` with a parametrisation `e`, of a smooth framing `τ` of its complement that is standard at
infinity and of a propagator `η` for `τ`, where `p` is the Pontryagin number of `τ` and `Z` the
series of the configuration space integrals of `η`.

See more: ohtsuki-problems-invariants p.60
See more: kuperberg-thurston-perturbative-3-manifold p.4
See more: kuperberg-thurston-perturbative-3-manifold p.29
Convention: of the source's decorations only framings are taken; the product is disjoint union, so `log z` is `I_n - δ_n` with `δ_n = (p/4) δ` and `δ = 4 Σ r_n`, read off a framing of the three-sphere; that one `δ` serves all rational homology spheres and that `z` depends on no choice are theorems, not assumed -/
def IsKKTValue (δ : Jacobi.Space.Completed ℝ) (M : BordismB.ClosedOrientedManifold 3)
    (z : Jacobi.Space.Completed ℝ) : Prop :=
  IsRationalHomologySphere (𝓡 3) M.carrier ∧ IsFramingAnomaly δ ∧
  ∃ e r τ η p Z, Manifold.IsPropagator M.orientation e r τ η ∧
    Manifold.IsAsymptoticFramingNumber M.orientation e r τ p ∧
    Jacobi.Space.IsConfigurationSeries M.orientation η Z ∧
    z = correctedSeries δ p Z

end Manifold3

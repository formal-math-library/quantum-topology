/-
The Pontryagin number of a framing of a three-manifold.
-/
import Canon.Bordism.Signature
import Canon.Manifold.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Propagator
import Canon.Manifold.Integral
import Canon.Manifold.Signature
import Canon.Manifold.HodgeStar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The Pontryagin number of a framing

Let `τ` be a framing of a closed oriented three-manifold `M` and `W` a compact oriented
four-manifold bounded by `M`.  The outward normal and `τ` trivialise the tangent bundle of `W`
along the boundary, and `p₁(TW; τ)` is the first Pontryagin number of `TW` relative to this
trivialisation.  By Chern–Weil theory it is

`∫_W -tr (R ∧ R) / 8π²`

for the curvature `R` of any connection on `TW` for which the trivialisation is parallel near
the boundary.  The Pontryagin number of the framing, also called its Hirzebruch defect, is
`p₁(τ) = p₁(TW; τ) - 3 sign W`.

## Main definitions

* `Manifold.christoffelOneForm`, `Manifold.chartCurvature`: a connection on the tangent bundle
  and its curvature, read in a chart.
* `Manifold.pontryaginForm`: the form `-tr (R ∧ R) / 8π²`.
* `Manifold.IsParallelNearBoundary`: the trivialisation by the outward normal and `τ` is parallel
  near the boundary.
* `Manifold.IsFramingNumber o τ p`: `p` is the Pontryagin number `p₁(τ)` of a framing of a closed
  manifold.
* `Manifold.IsAsymptoticFramingNumber o e r τ p`: the same for a framing of the complement of a
  point that is standard at infinity.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The model space of a bounding manifold of a three-manifold. -/
abbrev BoundingModel : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)

/-- The standard basis of the model space, the normal direction first. -/
def boundingBasis : Basis (Fin 4) ℝ BoundingModel :=
  ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex finSumFinEquiv

/-- The determinant form of the model space, with value one on the standard basis. -/
def boundingVolume : BoundingModel [⋀^Fin 4]→L[ℝ] ℝ :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeFormL rfl).compContinuousLinearMap
    (boundingBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (Equiv.refl _)).toLinearMap.toContinuousLinearMap

section Connection

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ W]
  (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
    (fun x : W => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))

/-- The connection one-form in the chart at `x`, at the coordinates `z`: its value on `w` takes
the basis vector `b` to the coordinates of `∇_w ∂_b`, for the coordinate vector fields `∂_b`. -/
def christoffelOneForm (x : W) (z w : BoundingModel) : Module.End ℝ BoundingModel :=
  boundingBasis.constr ℝ fun j =>
    tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z) x
      ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
      (cov (fun y => tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) x y y (boundingBasis j))
        ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
        (tangentCoordChange ((𝓡∂ 1).prod (𝓡 3)) x ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z)
          ((extChartAt ((𝓡∂ 1).prod (𝓡 3)) x).symm z) w))

/-- The curvature `R(a, b) = (∂ₐ A) b - (∂_b A) a + [A a, A b]` at `x` of the connection, with `A`
its one-form in the chart at `x`, as an endomorphism of the coordinates of tangent vectors. -/
def chartCurvature (x : W) (a b : BoundingModel) : Module.End ℝ BoundingModel :=
  boundingBasis.constr ℝ fun j =>
    fderivWithin ℝ (fun z => christoffelOneForm cov x z b (boundingBasis j))
        (range ((𝓡∂ 1).prod (𝓡 3))) (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a -
      fderivWithin ℝ (fun z => christoffelOneForm cov x z a (boundingBasis j))
        (range ((𝓡∂ 1).prod (𝓡 3))) (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b +
      (christoffelOneForm cov x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a *
          christoffelOneForm cov x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b -
        christoffelOneForm cov x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) b *
          christoffelOneForm cov x (extChartAt ((𝓡∂ 1).prod (𝓡 3)) x x) a) (boundingBasis j)

/-- The Pontryagin form `-tr (R ∧ R) / 8π²` of a connection on the tangent bundle of a
four-manifold, a form of top degree: the multiple of the determinant of the chart at each point
by its value on the coordinate frame there. -/
def pontryaginForm (x : W) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x [⋀^Fin 4]→L[ℝ] ℝ :=
  (-(1 / (32 * Real.pi ^ 2)) * ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      LinearMap.trace ℝ BoundingModel
        (chartCurvature cov x (boundingBasis (σ 0)) (boundingBasis (σ 1)) *
          chartCurvature cov x (boundingBasis (σ 2)) (boundingBasis (σ 3)))) •
    (show BoundingModel [⋀^Fin 4]→L[ℝ] ℝ from boundingVolume)

end Connection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The fields that trivialise the tangent bundle of a bounding manifold near its boundary, at
the point of half-line coordinate `p.1` over `p.2`, before they are carried by the collar: the
outward normal `-∂_t`, then the three fields of the framing `τ`. -/
def collarFrame (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (p : EuclideanHalfSpace 1 × M) : Fin 4 → BoundingModel :=
  Fin.cases (-EuclideanSpace.single 0 1, 0) fun i => (0, τ p.2 (EuclideanSpace.single i 1))

/-- The connection `cov` on the tangent bundle of the bounding manifold `W` makes the
trivialisation by the outward normal and `τ` parallel near the boundary: for some `ε > 0`, every
vector field that agrees with one of the four fields of the trivialisation at the points of the
collar of coordinate less than `ε` has covariant derivative zero there. -/
def IsParallelNearBoundary (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
    (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < ε →
      s (W.collar p) =
        mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < ε → cov s (W.collar p) = 0

/-- The number `p` is the **Pontryagin number** `p₁(τ) = p₁(TW; τ) - 3 sign W` of the smooth
framing `τ` of the closed oriented three-manifold `(M, o)`: there are a compact oriented
four-manifold `W` bounded by `M`, its signature `s`, and a smooth connection on `TW` for which
the trivialisation of `TW` along the boundary by the outward normal and `τ` is parallel near the
boundary, such that `p` is the integral over `W` of `-tr (R ∧ R) / 8π²` minus `3 s`.  By
Chern–Weil theory the integral is the first Pontryagin number of `TW` relative to the
trivialisation, and the difference does not depend on `W`: that it is the Hirzebruch defect, which
is defined by characteristic classes, is
`ComparisonTheorems.FramingNumber.isFramingNumber_iff_eq_hirzebruchDefect_proved`.

See more: ohtsuki-problems-invariants p.60
Convention: the relative number is taken by Chern–Weil theory; `M` is the boundary of `W` with the outward normal first, which is also the first vector of the trivialisation; the signature is that of the form on `H²(W, ∂W; ℝ)`; framings are smooth and positive. -/
def IsFramingNumber [T2Space M] (o : Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : ℝ) : Prop :=
  letI : MeasurableSpace BoundingModel := borel BoundingModel
  haveI : BorelSpace BoundingModel := ⟨rfl⟩
  IsFraming o τ ∧
  IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i q => τ q (EuclideanSpace.single i 1)) univ ∧
  ∃ (W : BordismB.Bounding (𝓡 3) M o) (s : ℤ)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)),
    IsSignature 1 W.orientation s ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
    IsParallelNearBoundary W τ cov ∧
    p = integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (pontryaginForm cov) - 3 * (s : ℝ)

/-- The framings `τ'` of the manifold and `h` of the closed ball of radius `ρ` agree: on the
complement of `e (closedBall 0 ρ)` the framing `τ'` is `τ`, and at `e w` it is the image of
`h w` by the differential of `e` at `w`. -/
def IsFilledFraming (e : EuclideanSpace ℝ (Fin 3) → M) (ρ : ℝ)
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
  (∀ x, x ∉ e '' Metric.closedBall 0 ρ → τ' x = τ x) ∧
    ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ, ∀ v : EuclideanSpace ℝ (Fin 3),
      τ' (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (h w v)

/-- The number `p` is the **Pontryagin number** `p₁(τ)` of the framing `τ` of the complement of
`∞ = e 0` in the closed oriented three-manifold `(M, o)`, standard at infinity within radius
`r`, normalised to vanish for the translations of `ℝ³ = S³ \ ∞`: a framing `h` of a smaller ball
around `∞` that fills `τ` to a framing of `M` fills in the same way the frame of translations to
a framing of the three-sphere, and `p` is the difference of the Pontryagin numbers of these two
framings of closed manifolds.

See more: ohtsuki-problems-invariants p.60
Convention: the point at infinity is filled by the same framing in `M` and in the sphere, and the number of the sphere is subtracted; with the outward normal this is the relative number of `TW` with the boundary trivialisation of `τ`, less `3 sign W`. -/
def IsAsymptoticFramingNumber [T2Space M] (o : Orientation (𝓡 3) M)
    (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : ℝ) : Prop :=
  IsStandardAtInfinity o e r τ ∧
  ∃ (ρ : ℝ) (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (e₀ φ₀ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (τ₀ τ₀' : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (q q₀ : ℝ),
    0 < ρ ∧ ρ < r ∧
    IsEndParametrisation (sphereOrientation 3) e₀ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₀ ∧ Function.Injective φ₀ ∧ range φ₀ = {e₀ 0}ᶜ ∧
    (∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀ (EuclideanGeometry.inversion 0 1 w) = e₀ w) ∧
    (∀ x v, τ₀ (φ₀ x) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v) ∧
    IsFilledFraming e ρ h τ τ' ∧ IsFilledFraming e₀ ρ h τ₀ τ₀' ∧
    IsFramingNumber o τ' q ∧ IsFramingNumber (sphereOrientation 3) τ₀' q₀ ∧
    p = q - q₀

end Manifold

/-
Solutions of the Seiberg-Witten equations for perturbations that change in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.FixesTime

/-!
# Solutions for moving perturbations

The perturbation of the Seiberg-Witten equations on the product of the line with a closed
three-manifold may change in time. Large perturbations have solutions with vortices along a given
surface, even if their length is not constant and has zeros. We define these solutions, and the
fields from which they are constructed. Solutions come in families, on which the means of the
curvature against fixed one-forms serve as clocks.

## Main definitions

* `SeibergWitten.VortexSurface.IsPerturbedLine`, `SeibergWitten.VortexSurface.IsMovingLine`:
  solutions that converge at both ends.
* `SeibergWitten.VortexSurface.HasMonopoleEnds`: perturbations that move for a while.
* `SeibergWitten.VortexSurface.IsVacuumOff`: spinors that are small only near zeros of a section.
* `SeibergWitten.VortexSurface.IsNearWithin`: solutions that are near each other, up to gauge.
* `SeibergWitten.VortexSurface.curvatureMean`, `SeibergWitten.VortexSurface.clockField`: a clock
  and its derivative.
* `SeibergWitten.VortexSurface.IsRigidWith`: solutions that are isolated for given clocks.
* `SeibergWitten.VortexSurface.HasSmallSquares`, `SeibergWitten.VortexSurface.HasSmallMeans`: small
  variations that nearly solve the equations.
* `SeibergWitten.VortexSurface.IsMovingStart`: approximate solutions with uniform estimates.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ)

/-- The path `z` of pairs solves the equations on the product with the line, perturbed by `p t` at
the time `t`. It tends to the pair `x` and to a gauge transform of `y`. -/
structure IsPerturbedLine (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (x y : MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothFamily z
  flow (t : ℝ) : timeDeriv 1 z t = -gradient he u (p t) (z t)
  tendsto_atBot : TendsToField e atBot z x
  exists_tendsto_atTop : ∃ g ∈ gaugeGroup Y, TendsToField e atTop z (gaugeField he u g y)

/-- The path `z` of pairs solves the equations on the product with the line, perturbed by the
one-form `w t` at the time `t`, and has the ends `x` and `y`, up to gauge. -/
abbrev IsMovingLine (x y : MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsPerturbedLine he u (fun t _ => (w t, 0)) x y z

/-- Off the zeros of `σ` the spinor `φ` is nearly as large as those of the vacua, where `r` is the
greatest length of the perturbation `w`. -/
def IsVacuumOff (σ : ℝ → Y → ℍ[ℝ]) (r δ : ℝ) (φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∀ t y, δ ≤ ‖σ t y‖ → √(w t y ⬝ᵥ w t y) ≤ ‖φ t y‖ ^ 2 + δ * r

/-- The inverse of the length on which solutions for the perturbation `w` change, where `r` is its
greatest length. At the zeros this is `r ^ (1 / 3)`. -/
def localScale (r t : ℝ) (y : Y) : ℝ := (w t y ⬝ᵥ w t y + r ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ)

/-- Up to a gauge transformation on the product with the line the paths `y` and `z` differ by at
most `s` at each point. -/
def IsNearWithin (s : ℝ → Y → ℝ) (y z : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∃ γ : ℝ × Y → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ ∧ ∀ t q, ‖γ (t, q)‖ = 1 ∧
    ‖deriv (fun s => γ (s, q)) t‖ ≤ s t q ∧
    let x := gaugeField he u (fun q => γ (t, q)) (y t)
    ‖x.1 q - (z t).1 q‖ ≤ s t q ∧ ‖x.2 q - (z t).2 q‖ ≤ s t q

/-- The derivative of the mean of the curvature against the one-form `η` with the weight `b`, as a
field on the product with the line. -/
def clockField (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : SpinorPair :=
  WithLp.toLp 2 ((2 * b t) • imQ fun k => frameCurl he (fun i y => η y i) k y, 0)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The perturbation `w` moves for a while only, and the pairs `x` and `y` are non-degenerate
monopoles for its ends. -/
def HasMonopoleEnds [T2Space Y] [CompactSpace Y] (x y : MonopoleFloer.Field Y) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) ∧
    ∃ (S : ℝ) (w₀ w₁ : Y → Fin 3 → ℝ), (∀ t, t ≤ -S → w t = w₀) ∧ (∀ t, S ≤ t → w t = w₁) ∧
      ∀ p ∈ ({(w₀, x), (w₁, y)} : Set ((Y → Fin 3 → ℝ) × MonopoleFloer.Field Y)),
        IsTame he u (fun _ => (p.1, 0)) ∧
        FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (p.1, 0)) p.2 ∧
        MonopoleFloer.IsNondegenerate he u (fun _ => (p.1, 0)) (blowUp e p.2)

/-- The mean of the curvature of a path against the one-form `η`, with the weight `b`. -/
def curvatureMean (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) : ℝ :=
  ∫ t, b t * ∫ y, η y ⬝ᵥ starCurvature he u (z t).1 y ∂frameVolume e

/-- The equations linearised at the path `z` are onto, and the products with the fields `W i`
control their kernel. -/
structure IsRigidWith {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair) (z : ℝ → MonopoleFloer.Field Y) :
    Prop where
  exists_adjoint_le : ∃ K : ℝ, ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
    pathMean e U ≤ K * pathMean e (pathHessian he u (-1) (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) U)
  exists_le : ∃ K : ℝ, ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
    pathMean e V ≤ K * (pathMean e (pathHessian he u 1 (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) V) +
        ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)

/-- If a small variation `V` of the pair `(A, φ)` nearly solves the equations, its quadratic term is
small in the dual norm. Here `Λ` is the size of `(A, φ)`, and slow parts are taken where `χ` is one.
-/
def HasSmallSquares (v m : ℝ → Y → Fin 3 → ℝ) (K τ ρ : ℝ) (χ Λ : ℝ → Y → ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∀ (b : ℝ → ℝ) (V : ℝ → Y → SpinorPair) (δ R : ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → 0 ≤ δ →
    K * δ ≤ 1 → (∀ t y, ‖V t y‖ ≤ δ * Λ t y) → pathMean e (fun t y => b t • V t y) ≤ R →
    pathMean e (fun t y => deriv b t • V t y) ≤ R →
    pathMean e (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R →
    pathFour e (fun t y => b t • V t y) ≤ ρ ^ (1 / 2 + τ) * R ∧
    pathFour e (fun t y => b t • fastVariation he u v m χ V t y) ≤ ρ ^ τ * R ∧
    ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
      |∫ p : ℝ × Y, b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
        K * δ * R * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U))

/-- A small variation `V` of the pair `(A, φ)` that nearly solves the equations is small in mean
square, too. Here `Λ` is the size of `(A, φ)`. -/
def HasSmallMeans (K : ℝ) (Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∀ (b : ℝ → ℝ) (V : ℝ → Y → SpinorPair) (δ R : ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → 0 ≤ δ →
    K * δ ≤ 1 → (∀ t y, ‖V t y‖ ≤ δ * Λ t y) → pathMean e (fun t y => deriv b t • V t y) ≤ R →
    pathMean e (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R →
    pathMean e (fun t y => b t • V t y) ≤ K * (δ * √(∫ t, (b t ^ 2 + deriv b t ^ 2)) + R)

/-- The pair `(A, φ)` on the product with the line nearly solves the equations with the moving
perturbation `w`. Before the time `-ρ ^ τ` and after `ρ ^ τ` nothing moves. The linearised equations
are uniformly onto, and the fields `W i` control their kernel. -/
structure IsMovingStart [T2Space Y] [CompactSpace Y] (v m : ℝ → Y → Fin 3 → ℝ) (K τ ρ : ℝ)
    (χ : ℝ → Y → ℝ) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff_perturbation :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2
  contMDiff_unit : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2
  dotProduct_unit (t : ℝ) (y : Y) : v t y ⬝ᵥ v t y = 1
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  eq_end (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) (t : ℝ) (ht : ρ ^ τ ≤ t) :
    w (s * t) = w (s * ρ ^ τ) ∧ v (s * t) = v (s * ρ ^ τ) ∧ m (s * t) = m (s * ρ ^ τ) ∧
      χ (s * t) = χ (s * ρ ^ τ) ∧ A (s * t) = A (s * ρ ^ τ) ∧ φ (s * t) = φ (s * ρ ^ τ)
  isTame_end (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) : IsTame he u fun _ => (w (s * ρ ^ τ), 0)
  norm_perturbation_le (t : ℝ) (y : Y) : ‖w t y‖ ≤ K * ρ ^ 2
  norm_pathDeriv_le (t : ℝ) (y : Y) (i : Fin 4) : ‖pathDeriv e w t y (unit i)‖ ≤ K * ρ ^ 2
  norm_le (t : ℝ) (y : Y) : ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
    ‖pathError he u w A φ t y‖ ≤ ρ ^ (1 + τ)
  norm_spinor_le (t : ℝ) (y : Y) : ‖φ t y‖ ≤ K * localScale w (ρ ^ 2) t y
  windowMean_le (s : ℝ) : windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)
  isUniformlyOnto : IsUniformlyOnto he u v m τ ρ χ A φ
  hasSmallSquares : HasSmallSquares he u v m K τ ρ χ (localScale w (ρ ^ 2)) A φ
  hasSmallMeans : HasSmallMeans he u K (localScale w (ρ ^ 2)) A φ
  exists_clock : ∃ U : Fin k → ℝ → Y → SpinorPair,
    (∀ i, IsTestField univ (U i) ∧ ∀ t y, (U i t y).fst.re = 0) ∧
    let W' (i : Fin k) (t : ℝ) (y : Y) := W i t y - pathHessian he u (-1) A φ (U i) t y
    (∀ i t y, ‖U i t y‖ ≤ K * pathMean e (W' i) ∧ (K ≤ |t| → U i t y = 0)) ∧
      FixesTime he u K A φ W'
  pathMean_scale_le (f : ℝ → Y → ℝ) (hf : IsTestField univ f) :
    pathMean e (fun t y => localScale w (ρ ^ 2) t y * f t y) ^ 2 ≤
      K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
        pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2)

end SeibergWitten.VortexSurface

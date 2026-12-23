/-
Currents on the product of the line with a three-manifold that are positive for a moving field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm
import Canon.Lemmas.SeibergWitten.MovingPath.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Currents for a moving field

Solutions of the Seiberg-Witten equations on `ℝ × Y` for a large moving one-form `w` have vortices
along surfaces that are holomorphic for the almost complex structure given by `w`. The zeros of the
part of the spinors along the vacuum are described by closed two-forms. Their limits are functionals
on two-forms. The field may have zeros, and there the two-forms have to be small.

## Main definitions

* `SeibergWitten.MovingPath.PathForm`: two-forms on `ℝ × Y` with components in a frame.
* `SeibergWitten.MovingPath.PathForm.ofOneForm`: the derivative of a one-form.
* `SeibergWitten.MovingPath.IsPositiveAt`: two-forms that are positive on complex planes.
* `SeibergWitten.MovingPath.IsPositiveCurrent`: closed positive functionals.
* `SeibergWitten.MovingPath.IsZeroForm`: the closed two-form of the zeros of a solution.
* `SeibergWitten.MovingPath.TendsToCurrent`: convergence of two-forms to a functional.
* `SeibergWitten.MovingPath.energyDensity`: the energy of a path at a point.
* `SeibergWitten.MovingPath.IsLargeSequence`: solutions for large perturbations with bounded energy.
-/

open EmbeddedContact Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- The two-form `dt ∧ θ.1 + * θ.2` on `ℝ × Y`, with the components of `θ.1` and `θ.2` in a frame
of `Y`. -/
abbrev PathForm (Y : Type*) := (ℝ → Y → Fin 3 → ℝ) × (ℝ → Y → Fin 3 → ℝ)

/-- The two-form `dt ∧ η + * ζ` is not negative on the planes that are complex for the field `w`. -/
def IsPositiveAt (w η ζ : Fin 3 → ℝ) : Prop :=
  √((η - ζ) ⬝ᵥ (η - ζ)) * √(w ⬝ᵥ w) ≤ (η + ζ) ⬝ᵥ w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

namespace PathForm

/-- The two-form is smooth, and it vanishes for large times. -/
structure IsTest (θ : PathForm Y) : Prop where
  smooth_fst : IsSmoothFunctionFamily θ.1
  smooth_snd : IsSmoothFunctionFamily θ.2
  exists_eq_zero : ∃ R, ∀ t, R ≤ |t| → θ.1 t = 0 ∧ θ.2 t = 0

/-- At each point the length of the two-form is at most `C` times that of `w`. -/
def IsBoundedBy (w : ℝ → Y → Fin 3 → ℝ) (C : ℝ) (θ : PathForm Y) : Prop :=
  ∀ t y, ‖θ.1 t y‖ + ‖θ.2 t y‖ ≤ C * √(w t y ⬝ᵥ w t y)

/-- The components of the two-form `τ` in the frame `e`. -/
def ofForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) : PathForm Y :=
  (fun t y k => τ (t, y) ![(1, 0), (0, e k y)],
    fun t y k => τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)])

/-- The product of two two-forms, as a function. -/
def wedge (θ τ : PathForm Y) (t : ℝ) (y : Y) : ℝ := θ.1 t y ⬝ᵥ τ.2 t y + θ.2 t y ⬝ᵥ τ.1 t y

variable [IsManifold (𝓡 3) ∞ Y]

/-- The derivative of the one-form `f dt + α t`. -/
def ofOneForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → ℝ)
    (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : PathForm Y :=
  (fun t y k => deriv (fun s => formField e (α s) y k) t - frameDeriv e k (f t) y,
    fun t => curlField e (α t))

end PathForm

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The functional `T` on two-forms that are small near the zeros of `w` is closed, it is positive
for the complex structure given by `w`, and its mass is bounded at bounded times. -/
structure IsPositiveCurrent (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ)
    (T : PathForm Y →ₗ[ℝ] ℝ) : Prop where
  map_ofOneForm (f : ℝ → Y → ℝ) (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (hf : IsSmoothFunctionFamily f) (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (h0 : ∃ R, ∀ t, R ≤ |t| → f t = 0 ∧ α t = 0)
    (h1 : ∃ C, ∀ t y, |f t y| + ‖formField e (α t) y‖ ≤ C * (w t y ⬝ᵥ w t y))
    (h2 : ∃ C, (PathForm.ofOneForm e f α).IsBoundedBy w C) : T (PathForm.ofOneForm e f α) = 0
  nonneg (θ : PathForm Y) (hθ : θ.IsTest) (h1 : ∃ C, θ.IsBoundedBy w C)
    (h2 : ∀ t y, IsPositiveAt (w t y) (θ.1 t y) (θ.2 t y)) : 0 ≤ T θ
  exists_abs_le : ∃ C, ∀ (s M : ℝ) (θ : PathForm Y), θ.IsTest → θ.IsBoundedBy w M →
    (∀ t ∉ Icc s (s + 1), θ.1 t = 0 ∧ θ.2 t = 0) → |T θ| ≤ C * M

/-- The closed two-form `τ` describes the zeros of the part along the vacuum of the path `z`, which
solves the equations for the perturbation `w`. Off the zeros of `w`, in all coordinates `Φ` and for
all unit sections `q` of the line bundle of the vacuum, it is the form of the zeros of the
coordinate. -/
def IsZeroForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) (W : Set (ℂ × ℂ)), IsOpen W →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ContDiffOn ℝ ∞ q W →
    (∀ p ∈ W, w (Φ p).1 (Φ p).2 ≠ 0 ∧ ‖q p‖ = 1 ∧ imQ (w (Φ p).1 (Φ p).2) * q p =
      √(w (Φ p).1 (Φ p).2 ⬝ᵥ w (Φ p).1 (Φ p).2) • (q p * imQ (direction he u (Φ p).2))) →
    ∀ p ∈ W, boxForm Φ τ p =
      windingForm (fieldCoordinate he u (fun t y => √(w t y ⬝ᵥ w t y)) z Φ q)
        (lineConnection he u (fun t => (z t).1) Φ q) p

/-- Off the zeros of `w` the two-forms `τ n` tend to the functional `T` along the filter `L`. -/
def TendsToCurrent [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (w : ℝ → Y → Fin 3 → ℝ) {ι : Type*} (L : Filter ι)
    (τ : ι → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (T : PathForm Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ θ : PathForm Y, θ.IsTest →
    (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      Tendsto (fun n => ∫ p : ℝ × Y, θ.wedge (.ofForm e (τ n)) p.1 p.2
        ∂(volume.prod (frameVolume e))) L (𝓝 (T θ))

/-- The density of the energy of the path `z` for the perturbation `w`: the squares of the
covariant derivatives of the spinor, of the curvature, and of the difference of the vector of the
spinor and `w`. -/
def energyDensity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (t : ℝ) (y : Y) : ℝ :=
  gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
    ∑ k, (deriv (fun s => (z s).1 y k) t ^ 2 + MonopoleFloer.starCurvature he u (z t).1 y k ^ 2 +
      (spinorVector (direction he u y) ((z t).2 y) k - w t y k) ^ 2)

/-- The paths `z n` solve the equations for the perturbations `r n • F n`, where `r n` tends to
infinity. In unit intervals of time the energy is at most a multiple of `r n`. The fields `F n` have
bounded derivatives and tend to `F₀`. -/
structure IsLargeSequence [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (F : ℕ → ℝ → Y → Fin 3 → ℝ) (F₀ : ℝ → Y → Fin 3 → ℝ)
    (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop where
  tendsto_strength : Tendsto r atTop atTop
  smooth (n : ℕ) : IsSmoothFunctionFamily (F n)
  smooth_limit : IsSmoothFunctionFamily F₀
  isFlowOn (n : ℕ) : IsFlowOn he u (fun t _ => (r n • F n t, 0)) univ (z n)
  tendsto_field (t : ℝ) (y : Y) : Tendsto (fun n => F n t y) atTop (𝓝 (F₀ t y))
  exists_derivSize_le : ∃ D, (∀ t y, derivSize e 1 F₀ t y ≤ D) ∧
    ∀ s, ∀ᶠ n in atTop, ∀ t ∈ Icc s (s + 1), ∀ y, derivSize e 3 (F n) t y ≤ D
  exists_integral_le : ∃ E, ∀ s, ∀ᶠ n in atTop, ∫ p in Icc s (s + 1) ×ˢ univ,
    energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ E * r n

end SeibergWitten.MovingPath

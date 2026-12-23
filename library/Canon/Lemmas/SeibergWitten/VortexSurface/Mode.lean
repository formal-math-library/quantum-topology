/-
The zero modes of the linearised Seiberg-Witten equations along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Massive
import Canon.Lemmas.SeibergWitten.VortexSurface.Field

/-!
# Zero modes along holomorphic curves

Translations of a vortex along the zeros of `σ` are the slow directions of the Seiberg-Witten
equations, linearised at the field of `VortexSurface.Field`. They belong to the normal fields of the
curve, and the linearised equations take them to modes of a second type.

Normal fields are sections of the line bundle near the curve that are constant on the normal discs.
The norms are those of functions on the product.

## Main definitions

* `SeibergWitten.VortexSurface.IsNormalSection`: sections that are normal coordinates of a curve.
* `SeibergWitten.VortexSurface.pathHessian`: the linearised equations on the product.
* `SeibergWitten.VortexSurface.spread`, `SeibergWitten.VortexSurface.normalField`: functions and
  normal fields that are constant on normal discs.
* `SeibergWitten.VortexSurface.mode`, `SeibergWitten.VortexSurface.comode`: the modes of both types.
* `SeibergWitten.VortexSurface.curveOperator`: the linearised equation of the curve.
* `SeibergWitten.VortexSurface.pathMean`, `SeibergWitten.VortexSurface.curveMean`: norms in mean
  square on the product and on the curve.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)

/-- On the set `Ω` the zeros of the section `σ` of the line bundle `v σ = σ n` are a holomorphic
curve, and `σ` is a normal coordinate of it up to terms of third order. The one-form `P` and the
spinor `B` contain the first order of the Dirac operator of `σ` at the curve. -/
structure IsNormalSection (Ω : Set (ℝ × Y)) (σ P B : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2
  exists_norm_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e σ l t y‖ ≤ C ∧
    ‖pathDerivs e P l t y‖ ≤ C ∧ ‖pathDerivs e B l t y‖ ≤ C
  imQ_mul (t : ℝ) (y : Y) : imQ (v t y) * σ t y = σ t y * imQ (direction he u y)
  imQ_mul_spinor (t : ℝ) (y : Y) : imQ (v t y) * B t y = -(B t y * imQ (direction he u y))
  exists_pathDirac_le : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖pathDirac he u P σ t y -
    (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)‖ ≤ C * ‖σ t y‖ ^ 2
  exists_normalVector_le : ∃ C, ∀ t y, (t, y) ∈ Ω → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      |‖normalVector e σ t y w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2

/-- The symbol of the linearised equations on the product, at the covector with components `c`. For
`s = -1` it is that of the formal adjoint. -/
def pathSymbol (s : ℝ) (c : ℍ[ℝ]) (V : SpinorPair) : SpinorPair :=
  WithLp.toLp 2 ((c.im + (s * c.re : ℝ)) * V.fst, ((s * c.re : ℝ) - c.im) * V.snd)

/-- The terms of the linearised equations that are linear in the one-form `a` and the spinor `φ`. -/
def fieldTerm (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) : SpinorPair :=
  massTerm (φ * imQ n) V +
    WithLp.toLp 2 (0, (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) * V.snd * imQ n))

/-- For `s = 1` the Seiberg-Witten equations on the product with gauge fixing, linearised at the
connection with the one-form `A` and the spinor `φ`; for `s = -1` the formal adjoint. -/
def pathHessian (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    SpinorPair :=
  ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k)) + sliceTerm u 0 he y (V t y) +
    fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)

/-- A function that is one near the zeros of `σ`, and zero where `σ` is larger than `d`. -/
def tubeCutoff (σ : ℝ → Y → ℍ[ℝ]) (d t : ℝ) (y : Y) : ℝ :=
  Real.smoothTransition (2 - 3 * ‖σ t y‖ / d)

/-- The function near the curve that is constant on the normal discs, with the values of `η`. -/
def spread {W : Type*} [AddCommGroup W] [Module ℝ W] (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → W) (t : ℝ) (y : Y) : W :=
  tubeCutoff σ d t y • η (foot (t, y)).1 (foot (t, y)).2

/-- The normal field near the curve with the values of `η`, as a section of the line bundle. -/
def normalField (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : ℍ[ℝ] :=
  alphaPart (v t y) (direction he u y) (spread σ d foot η t y)

/-- The linearised equation of the curve, on the normal field `η`. -/
def curveOperator (P B σ η : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  pathDirac he u P η t y - star (normalVector e σ t y (η t y)) * B t y

/-- The variation of a vortex at the distance `r` of its centre, for a translation that changes the
normal coordinate by `w`; `q` is the conjugate of its vector times `v`. -/
def modeValue (κ : ℝ) (g : ℂ → ℝ) (ρ r : ℝ) (q w : ℍ[ℝ]) : SpinorPair :=
  ρ • WithLp.toLp 2 (-(√(κ / 2) * (1 - (ρ * r * Real.exp (g (ρ * r : ℝ))) ^ 2)) • q,
    (Real.exp (g (ρ * r : ℝ)) * (1 + (ρ * r) ^ 2 * slope g (ρ * r))) • w)

/-- The variation of the vortex under the translation by the normal field `η`. -/
def mode (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ)
    (σ η : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : SpinorPair :=
  modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y (η t y)) * imQ (v t y)) (η t y)

/-- The mode of the second type with the spinor `w` at the curve. -/
def comode (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (σ w : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : SpinorPair :=
  modeValue κ g ρ ‖σ t y‖ (-(1 / 2 : ℝ) •
    (∑ k, unit k * w t y * imQ (direction he u y) * star (pathDeriv e σ t y (unit k))).im) (w t y)

/-- At the zeros of `σ` the spinor `w` is conormal: such are the values of the linearised equation
of the curve. -/
def IsConormal (σ w : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∀ t y, σ t y = 0 → ∀ a b : ℍ[ℝ], imQ (v t y) * a = a * imQ (direction he u y) →
    imQ (v t y) * b = b * imQ (direction he u y) → ⟪w t y, star (normalVector e σ t y a) * b⟫ = 0

/-- A smooth function with compact support in `Ω`. -/
def IsTestField (Ω : Set (ℝ × Y)) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : ℝ → Y → W) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
    HasCompactSupport (fun p : ℝ × Y => V p.1 p.2) ∧ tsupport (fun p : ℝ × Y => V p.1 p.2) ⊆ Ω

/-- The section `σ'` of the line bundle is so close to `σ` that vortices of width `ρ⁻¹` along the
zeros of both look alike near every point. -/
structure IsNearSection (σ : ℝ → Y → ℍ[ℝ]) (δ ρ : ℝ) (σ' : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ' p.1 p.2
  imQ_mul (t : ℝ) (y : Y) : imQ (v t y) * σ' t y = σ' t y * imQ (direction he u y)
  norm_le (t : ℝ) (y : Y) : ‖σ' t y - σ t y‖ ≤ δ
  norm_pathDeriv_le (t : ℝ) (y : Y) (i : Fin 4) :
    ‖pathDeriv e (fun s z => σ' s z - σ s z) t y (unit i)‖ ≤ δ
  norm_pathDerivs_le (t : ℝ) (y : Y) (i j : Fin 4) :
    ‖pathDerivs e (fun s z => σ' s z - σ s z) [i, j] t y‖ ≤ δ * ρ

/-- The norm of a path of functions in mean square. -/
def pathMean [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    {W : Type*} [NormedAddCommGroup W] (f : ℝ → Y → W) : ℝ :=
  √(∫ p : ℝ × Y, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))

/-- The norm of a path of functions and its first derivatives in mean square. -/
def pathMeanOne [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → Y → W) : ℝ :=
  pathMean e f + ∑ k, pathMean e fun t y => pathDeriv e f t y (unit k)

/-- The norm in mean square of the restriction of `η` to the curve, as a mean over normal discs. -/
def curveMean [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → W) : ℝ :=
  pathMean e (spread σ d foot η) / d

/-- The norm in mean square of the restriction of `η` to the curve and of its first derivatives. -/
def curveMeanOne [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (η : ℝ → Y → W) : ℝ :=
  curveMean e σ d foot η + ∑ k, curveMean e σ d foot fun t y =>
    pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k)

end SeibergWitten.VortexSurface

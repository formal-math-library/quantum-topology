/-
The linearised Seiberg-Witten equations on the product, deformed to complex linear ones.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Deformed linearised equations

Multiplication from the right by the unit fields `v` and `n` is a complex structure on variations of
a connection and a spinor, and on values of the linearised Seiberg-Witten equations. The part of the
equations that is not complex linear is of order zero. We subtract it at the times at which a
function `θ` is one. The same is done with the linearised equation of a holomorphic curve.

To invert these equations we add unknowns and equations that are given by functions `g` and `h` with
values in the quaternions. At vortices along the curve both work like functions on the curve.

## Main definitions

* `SeibergWitten.VortexSurface.turnPair`: the complex structure.
* `SeibergWitten.VortexSurface.deformedHessian`: the deformed linearised equations.
* `SeibergWitten.VortexSurface.borderField`: the further unknowns and equations.
* `SeibergWitten.VortexSurface.IsBorderedSolvable`: the deformed equation of the curve with further
  unknowns and equations can be solved.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Multiplication from the right by the vectors `v` and `n`. -/
def turnPair (v n : Fin 3 → ℝ) (V : SpinorPair) : SpinorPair :=
  WithLp.toLp 2 (V.fst * imQ v, V.snd * imQ n)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)

/-- The part of the linearised equations that is not complex linear. -/
def antilinearTerm (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    SpinorPair :=
  (1 / 2 : ℝ) • (pathHessian he u s A φ V t y + turnPair (v t y) (direction he u y)
    (pathHessian he u s A φ (fun s' z => turnPair (v s' z) (direction he u z) (V s' z)) t y))

/-- The linearised equations on the product for `s = 1`, and their formal adjoint for `s = -1`. They
are made complex linear where `θ` is one, and `δ` is subtracted there on spinors. -/
def deformedHessian (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → ℝ) (δ : ℝ) (V : ℝ → Y → SpinorPair)
    (t : ℝ) (y : Y) : SpinorPair :=
  pathHessian he u s A φ V t y -
    θ t • (antilinearTerm he u v s A φ V t y + WithLp.toLp 2 (0, δ • (V t y).snd))

/-- The one-form `h` as a variation that is concentrated at the vortices of the spinor `φ`, for a
perturbation of strength `r`. -/
def borderField (r : ℝ) (φ h : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : SpinorPair :=
  WithLp.toLp 2 (((‖φ t y‖ ^ 2 - r) / √r) • h t y, 0)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The linearised equation of the curve is made complex linear where `θ` is one, and `δ` is
subtracted there. With `p` unknowns more, for the functions `g`, and `q` equations more, for the
functions `h`, it can be solved weakly: for each conormal spinor `x` and vector `y` there are a
normal field `η` and numbers `s`, bounded by `K`, whose values have a large product with them. -/
def IsBorderedSolvable (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (Ω Ω' : Set (ℝ × Y))
    (θ : ℝ → ℝ) (δ : ℝ) {p q : ℕ} (g : Fin p → ℝ → Y → ℍ[ℝ]) (h : Fin q → ℝ → Y → ℍ[ℝ])
    (M : Matrix (Fin q) (Fin p) ℝ) (K : ℝ) : Prop :=
  ∀ (x : ℝ → Y → ℍ[ℝ]) (y : Fin q → ℝ), IsTestField Set.univ x →
    IsTestField Ω (spread σ d foot x) → IsConormal he u v σ x →
    ∃ (η w w' : ℝ → Y → ℍ[ℝ]) (s : Fin p → ℝ), IsTestField Set.univ η ∧
      IsTestField Ω' (spread σ d foot η) ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField Set.univ w ∧
      IsTestField Set.univ w' ∧ (∀ t y, σ t y = 0 →
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y ∧
        w' t y = curveOperator he u P B σ (normalField he u v σ d foot fun s' z =>
          η s' z * imQ (direction he u z)) t y) ∧
      let N := curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) + ∑ j, y j ^ 2
      curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2) + ∑ i, s i ^ 2 ≤
        K ^ 2 * N ∧
      N ≤ 2 * (curveIntegral e σ foot (fun t y => ⟪x t y, w t y - θ t •
          ((1 / 2 : ℝ) • (w t y + w' t y * imQ (direction he u y)) + δ • η t y)⟫) +
        ∑ i, s i * curveIntegral e σ foot (fun t y =>
          ⟪comodeForm e (direction he u y) σ t y (x t y), g i t y⟫) +
        ∑ j, y j * (curveIntegral e σ foot (fun t y =>
          ⟪star (normalVector e σ t y (η t y)) * imQ (v t y), h j t y⟫) + M.mulVec s j))

end SeibergWitten.VortexSurface

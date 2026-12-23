/-
Coordinates on parts of a holomorphic curve, and its linearised equation in them.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Coordinates on a curve

The zeros of a normal section are a holomorphic curve. In coordinates on an open part of it the
normal fields and the values of the linearised equation are functions on the plane, and the equation
is a differential operator of order one for such functions.

If the almost complex structure is `J` in coordinates in which the curve is a part of the plane, the
coefficients of this operator are given by the first derivatives of `J`.

## Main definitions

* `SeibergWitten.VortexSurface.curveLead`, `SeibergWitten.VortexSurface.curveTurn`,
  `SeibergWitten.VortexSurface.curveTerm`: the coefficients.
* `SeibergWitten.VortexSurface.IsCurveChart`: coordinates on a part of a curve.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Coefficients

variable (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (z : ℂ)

/-- The coefficient of the derivative along `1`, for the almost complex structure `J`. -/
def curveLead : ℂ →L[ℝ] ℂ :=
  .comp (.snd ℝ ℂ ℂ) (.comp (J (z, 0)) (.inr ℝ ℂ ℂ)) - (J (z, 0) (1, 0)).1.re • .id ℝ ℂ

/-- The coefficient of the derivative along `I`, for the almost complex structure `J`. -/
def curveTurn : ℂ →L[ℝ] ℂ :=
  -(J (z, 0) (1, 0)).1.im • .id ℝ ℂ

/-- The coefficient of order zero, for the almost complex structure `J`. -/
def curveTerm : ℂ →L[ℝ] ℂ :=
  .comp (.snd ℝ ℂ ℂ) (.comp (.apply ℝ (ℂ × ℂ) (1, 0)) (.comp (fderiv ℝ J (z, 0)) (.inr ℝ ℂ ℂ)))

end Coefficients

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- The map `F` from the open set `U` parametrises a part of the zeros of `σ`. There the functions
`g` on the plane are the normal fields `k g`, and the linearised equation is `k' (D g)`, where `D`
is the operator with the coefficients `A`, `A'`, `C`. The norms in mean square on the plane and on
the curve agree up to the factor `K`. -/
structure IsCurveChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (K : ℝ) (U : Set ℂ) (F : ℂ → ℝ × Y) (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (A A' C : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  exists_field (g : ℂ → ℂ) (hg : IsPlaneTest U g) : ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
    IsTestField univ w ∧ (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
    (∀ z ∈ U, η (F z).1 (F z).2 = k z (g z) ∧
      w (F z).1 (F z).2 = k' z (planeOperator A A' C g z)) ∧
    (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → η t y = 0 ∧ w t y = 0) ∧
    ∀ Ω : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ F '' tsupport g → p ∈ Ω) →
      IsTestField Ω (spread σ d foot η)
  curveOperator_eq (η : ℝ → Y → ℍ[ℝ]) (hη : IsTestField univ η)
    (hηs : IsTestField univ (spread σ d foot η))
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) (g : ℂ → ℂ) (z : ℂ)
    (hz : z ∈ U) (hg : ContDiffAt ℝ ∞ g z)
    (h : ∀ᶠ x in nhds z, η (F x).1 (F x).2 = k x (g x)) :
    curveOperator he u P B σ (normalField he u v σ d foot η) (F z).1 (F z).2 =
      k' z (planeOperator A A' C g z)
  exists_function (w : ℝ → Y → ℍ[ℝ]) (hw : IsTestField univ w) (hc : IsConormal he u v σ w)
    (Q : Set ℂ) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (h : ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ f, IsPlaneTest U f ∧ ∀ z ∈ U, w (F z).1 (F z).2 = k' z (f z)
  exists_conormal (f : ℂ → ℂ) (hf : IsPlaneTest U f) : ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧
    IsConormal he u v σ w ∧ (∀ z ∈ U, w (F z).1 (F z).2 = k' z (f z)) ∧
    ∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport f → w t y = 0
  curveIntegral_le (φ : ℝ → Y → ℍ[ℝ]) (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (Q : Set ℂ)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (h : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' Q)
    (g : ℂ → ℂ) (hg : (∀ z ∈ U, φ (F z).1 (F z).2 = k z (g z)) ∨
      ∀ z ∈ U, φ (F z).1 (F z).2 = k' z (g z)) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K * ∫ z in U, ‖g z‖ ^ 2 ∧
      ∫ z in U, ‖g z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2

end SeibergWitten.VortexSurface

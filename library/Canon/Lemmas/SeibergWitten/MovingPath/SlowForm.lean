/-
One-forms on the product of the line with a three-manifold, multiplied by slow functions.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FormValue

/-!
# One-forms with weights

To a closed positive functional on two-forms we apply the derivatives of one-forms that are
multiplied by functions of the time and of the point. If the functions of the time change slowly,
the derivatives stay positive.

## Main definitions

* `SeibergWitten.MovingPath.PathForm.ofSlowForm`: functions of the time.
* `SeibergWitten.MovingPath.PathForm.gradientWedge`: functions of the point.
* `SeibergWitten.MovingPath.IsStrictlyPositiveAt`: two-forms that are positive on complex planes.
* `SeibergWitten.MovingPath.VanishesOn`: sets on which a functional vanishes.
-/

open Manifold SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- The two-form `dt ∧ η + * ζ` is positive on the planes that are complex for the field `w`. -/
def IsStrictlyPositiveAt (w η ζ : Fin 3 → ℝ) : Prop :=
  √((η - ζ) ⬝ᵥ (η - ζ)) * √(w ⬝ᵥ w) < (η + ζ) ⬝ᵥ w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The functional `T` vanishes on the forms with closed support in `U`, if they are zero near the
zeros of the field `w`. -/
def VanishesOn (w : ℝ → Y → Fin 3 → ℝ) (T : PathForm Y →ₗ[ℝ] ℝ) (U : Set (ℝ × Y)) : Prop :=
  ∀ θ : PathForm Y, θ.IsTest → θ.closedSupport ⊆ U →
    (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) → T θ = 0

variable [IsManifold (𝓡 3) ∞ Y]

namespace PathForm

/-- The derivative of the one-form `f dt + α t`, if this form is multiplied by a function of the
time with the logarithmic derivative `c`. -/
def ofSlowForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (c : ℝ → ℝ) (f : ℝ → Y → ℝ)
    (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : PathForm Y :=
  ofOneForm e f α + (fun t y => c t • formField e (α t) y, 0)

/-- The product of the differential of the function `g` with the one-form `f dt + α t`. -/
def gradientWedge (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (g : Y → ℝ) (f : ℝ → Y → ℝ)
    (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : PathForm Y :=
  (fun t y k => -(f t y * frameDeriv e k g y),
    fun t y => (fun k => frameDeriv e k g y) ⨯₃ formField e (α t) y)

end PathForm

end SeibergWitten.MovingPath

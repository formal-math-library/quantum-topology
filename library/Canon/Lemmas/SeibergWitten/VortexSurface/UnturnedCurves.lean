/-
The identity as a unitary frame of a wide curve.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MiddleTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# Wide curves in the same frame

A wide curve may be turned by a unitary frame along the strip. The identity does not change it, and
the frame of no whole turns is the identity.

## Main results

* `FloerAnalysis.Orientation.middleTurn_zero`: no turns.
* `SeibergWitten.VortexSurface.WideCurve.turned_one`: **the identity does not turn a curve.**
-/

open FloerAnalysis FloerAnalysis.Orientation
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- No turns. -/
theorem middleTurn_zero : (middleTurn 0 : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 := by
  funext s
  ext v i
  simp [middleTurn, shiftEnd]

end FloerAnalysis.Orientation

namespace SeibergWitten.VortexSurface

private theorem isUnitaryFrame_one {d : ℕ} :
    IsUnitaryFrame (1 : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) where
  contDiff := contDiff_const
  hasCompactSupport := by
    simp only [Pi.one_apply, sub_self]
    exact .zero
  isUnit _ := isUnit_one
  commute _ := .one_left _
  left := rfl
  right := rfl
  eq_one _ := rfl
  norm_eq _ _ := rfl

private theorem isFramePotential_one {d : ℕ}
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    IsFramePotential 1 S S := fun s t => by
  simp [onHermitian_one, Pi.one_def]

/-- **The identity does not turn a curve.** -/
theorem WideCurve.turned_one {Y : Type*} {g : ℕ} (X : WideCurve Y g) : X.turned 1 = X := by
  have h1 : (X.turned 1).S = X.S :=
    isUnitaryFrame_one.unique (isFramePotential_turned isUnitaryFrame_one X)
      (isFramePotential_one _)
  rw [turned] at h1 ⊢
  cases X
  simp only [WideCurve.mk.injEq] at h1 ⊢
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, ?_, ?_, h1, trivial, trivial, ?_, ?_⟩ <;>
  simp [onHermitian_one, Pi.one_def]

end SeibergWitten.VortexSurface

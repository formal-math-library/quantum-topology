/-
Ball families in the model family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family

/-!
# Ball families in the model family

Along a holomorphic map of the ball into the coordinates on which every node is smoothed the
model curves form a holomorphic family of smooth curves, because a holomorphic map between
finite-dimensional spaces is analytic.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.isBallFamily_curveFamily`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- **The model family is a ball family along holomorphic maps avoiding the nodal curves.** -/
theorem isBallFamily_curveFamily (hN : ∃ f P r, F.Normalises f P r)
    {φ : (Fin d → ℂ) → Fin F.paramDim → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hsmall : ∀ b ∈ ball (0 : Fin d → ℂ) 1, ‖F.paramEquiv (φ b)‖ < 1 / 8)
    (hne : ∀ b ∈ ball (0 : Fin d → ℂ) 1, ∀ k, F.smoothing k (φ b) ≠ 0) :
    StableNodalCurve.IsBallFamily d fun b => F.curveFamily hN (φ b) := by
  have hw : F.IsSmoothingFamily fun b => F.paramEquiv (φ b) :=
    ⟨fun b hb => analyticOnNhd_of_differentiableOn isOpen_ball
        (F.paramEquiv.differentiable.comp_differentiableOn hφ) b hb,
      hsmall, fun b hb k => by rw [← F.smoothing_apply]; exact hne b hb k⟩
  have key : (fun b : ball (0 : Fin d → ℂ) 1 => F.curveFamily hN (φ b)) =
      fun b : ball (0 : Fin d → ℂ) 1 =>
        F.curve (F.paramEquiv (φ b)) hN (hsmall b b.2) := funext fun b => by
    unfold curveFamily
    congr 1
    exact F.familyParam_eq (hsmall b b.2)
  rw [key]
  exact F.isBallFamily_curve hw hN

end StableMappingClass.Moduli.CoverDiscs

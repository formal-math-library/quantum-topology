import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straight caps

A sheet extended over the handles of a filling by formulas: on a wide chart about each handle the
height of the piece is the squared radius less one, its suture function a multiple of the level
and the sheet an angle of the level; the height of the filling adds a gain near the axis in the
middle and the profile of the handle at the ends. So the children can be computed.

## Main definitions

* `Canon.Sutured.wideBox`, `Canon.Sutured.capGain`, `Canon.Sutured.cappedHeight`
* `Canon.Sutured.IsStraightAngle`, `Canon.Sutured.IsStraightCap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The domain of a wide chart about a handle. -/
def wideBox : Set (ℂ × ℝ) := ball 0 5 ×ˢ Ioo (-2) 2

/-- The gain on a squared radius: above one at zero, zero from four on, of slope above `-1`. -/
def capGain (s : ℝ) : ℝ := 3 / 2 * expNegInvGlue (4 - s)

/-- The height of a capped handle: the gain in the middle, the profile at the ends, and from
squared radius four on the height of the piece alone. -/
def cappedHeight (τ : ℝ → ℝ) (p : ℂ × ℝ) : ℝ :=
  ‖p.1‖ ^ 2 - 1 + (1 - Real.smoothTransition ((p.2 ^ 2 - 9 / 25) * 8)) * capGain (‖p.1‖ ^ 2) +
    Real.smoothTransition ((p.2 ^ 2 - 9 / 25) * 8) * τ p.2 *
      Real.smoothTransition ((4 - ‖p.1‖ ^ 2) / 2)

/-- The angle of a straight cap: it climbs strictly on `(-1/2, 1/2)` and is constant on either
side, there and at zero away from the levels. -/
structure IsStraightAngle (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  deriv_pos : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), 0 < deriv θ t
  eq_of_le : ∀ t, t ≤ -(1 / 2) → θ t = θ (-(1 / 2))
  eq_of_ge : ∀ t, 1 / 2 ≤ t → θ t = θ (1 / 2)
  ne_one : Circle.exp (θ (-(1 / 2))) ≠ 1 ∧ Circle.exp (θ 0) ≠ 1 ∧ Circle.exp (θ (1 / 2)) ≠ 1

/-- `Q` and `ψ` cap the sheet `φ` of `P` straight: on the wide charts by the formulas, elsewhere on
the piece they are `P` and `φ`, and the charts hold the circles parallel to filled sutures. -/
structure IsStraightCap (ι : N → M) (γ : ℝ → M) (P : Piece N) (φ : N → ℂ) (Q : Piece M)
    (ψ : M → ℂ) : Prop where
  isFilling : IsFilling ι γ P Q
  isSheet_piece : P.IsSheet φ
  isSheet : Q.IsSheet ψ
  apply_image : ∀ y ∈ P.side, ψ (ι y) = φ y
  exists_charts : ∃ (e : N → ℂ × ℝ → M) (τ θ : N → ℝ → ℝ) (C : ℝ), 0 < C ∧
    (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsStraightAngle (θ x) ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e x) wideBox ∧ IsOpenEmbedding (wideBox.domRestrict (e x)) ∧
      (∀ p ∈ wideBox, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e x) p)) ∧
      ∀ p ∈ wideBox, (e x p ∈ ι '' P.side ↔ 1 ≤ ‖p.1‖) ∧
        Q.height (e x p) = cappedHeight (τ x) p ∧ Q.sign (e x p) = C * p.2 ∧
        ψ (e x p) = Circle.exp (θ x p.2) ∧
        ∀ y ∈ P.side, ι y = e x p → P.height y = ‖p.1‖ ^ 2 - 1 ∧ P.sign y = C * p.2) ∧
    (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
      e y = e x ∧ τ y = τ x ∧ θ y = θ x) ∧
    (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' wideBox) (e y '' wideBox)) ∧
    (∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' wideBox) ∧
    (∀ y ∈ P.side, (∀ x ∈ P.filled, ι y ∉ e x '' wideBox) →
      Q.height (ι y) = P.height y ∧ Q.sign (ι y) = P.sign y) ∧
    ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' wideBox

end Canon.Sutured

end

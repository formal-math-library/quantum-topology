import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic

/-!
# Capped sheets

A capped sheet extends a sheet of a piece to a filling: in the charts about the handles it climbs
as a function of the level alone, so the circles parallel to filled sutures are capped by level
discs, which the core loop crosses upwards.

## Main definitions

* `Canon.Sutured.IsCappedSheet`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The angle of a capped sheet in a handle: monotone, and climbing at its levels, which are in
the middle. -/
structure IsHandleAngle (θ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ θ (Ioo (-2) 2)
  monotoneOn : MonotoneOn θ (Ioo (-2) 2)
  level : ∀ t ∈ Ioo (-2 : ℝ) 2, Circle.exp (θ t) = 1 → |t| < 1 ∧ 0 < deriv θ t

/-- `ψ` is a sheet of the filling `Q` that is `φ` on the piece and a function of the level in the
handles, and these hold exactly the circles of the rim that are parallel to filled sutures. -/
structure IsCappedSheet (ι : N → M) (γ : ℝ → M) (P : Piece N) (φ : N → ℂ) (Q : Piece M)
    (ψ : M → ℂ) : Prop where
  isFilling : IsFilling ι γ P Q
  isSheet : Q.IsSheet ψ
  apply_image : ∀ y ∈ P.side, ψ (ι y) = φ y
  exists_charts : ∃ (e : N → ℂ × ℝ → M) (τ θ : N → ℝ → ℝ),
    (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsHandleAngle (θ x) ∧
      ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → ψ (e x p) = Circle.exp (θ x p.2)) ∧
    (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
      e y = e x ∧ τ y = τ x ∧ θ y = θ x) ∧
    (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox)) ∧
    (∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) ∧
    ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔ ∃ x ∈ P.filled, ι y ∈ e x '' handleBox

end Canon.Sutured

end

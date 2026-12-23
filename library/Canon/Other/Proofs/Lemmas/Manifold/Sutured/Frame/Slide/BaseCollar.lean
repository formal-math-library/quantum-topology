import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic

/-!
# Collars between a copy of a square and its disc

A slide box holds a copy of the part of its base square under the top arc, off the discs. The tube
of the square carries it back along a collar that meets the discs only at its far end and keeps the
sheet, the sides of the sheet near it, the edge and the sign on the edge.

## Main definitions

* `Canon.Sutured.Frame.IsSquareCollar`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- A collar `H` from the copy `Q`, with the arc `Q₀`, into the part `X` of a disc with the arc
`A`. -/
structure Frame.IsSquareCollar (F : Frame O P) (φ : N → ℂ) (Q Q₀ X A : Set N) (H : N × ℝ → N) :
    Prop where
  continuousOn : ContinuousOn H (Q ×ˢ Icc 0 1)
  injOn : InjOn H (Q ×ˢ Icc 0 1)
  apply_zero : ∀ z ∈ Q, H (z, 0) = z
  apply_one : ∀ z ∈ Q, H (z, 1) ∈ X ∧ (H (z, 1) ∈ A ↔ z ∈ Q₀)
  off_discs : ∀ z ∈ Q, ∀ u ∈ Ico (0 : ℝ) 1, H (z, u) ∉ discSet P F.core F.disc
  core_neg : ∀ z ∈ Q, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, F.core j (H (z, u)) < 0
  sheet_iff : ∀ z ∈ Q, ∀ u ∈ Icc (0 : ℝ) 1, φ (H (z, u)) = 1 ↔ φ z = 1
  /-- Near the sheet the imaginary part keeps its sign. -/
  sides : ∀ z ∈ Q, φ z = 1 → ∀ᶠ w in 𝓝[Q] z, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    0 < t * (φ (H (w, u))).im ↔ 0 < t * (φ w).im
  height_eq_zero : ∀ z ∈ Q, ∀ u ∈ Icc (0 : ℝ) 1, P.height (H (z, u)) = 0 ↔ P.height z = 0
  sign_iff : ∀ z ∈ Q, P.height z = 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    0 < t * P.sign (H (z, u)) ↔ 0 < t * P.sign z

end Canon.Sutured

end

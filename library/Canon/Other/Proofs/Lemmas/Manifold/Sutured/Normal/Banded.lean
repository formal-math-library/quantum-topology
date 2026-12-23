import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.StraightBand
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Banded maps

A banded map climbs in a band about the sutures on a chosen side of each, as a monotone function
of the suture function times its values on the sutures, along which its angle is monotone, and
off the band no part of the edge has its border in the rim seen from one side.

## Main definitions

* `Canon.Sutured.Piece.IsBanded`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A map climbing in the band on the side `o` of each suture, with monotone angle along the
sutures, and with no part off the band to clear. -/
structure IsBanded (P : Piece N) (δ : ℝ) (o : N → ℝ) (e : N × ℝ → N) (φ : N → ℂ) :
    Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  chart : P.IsBandChart δ e
  turning : ∀ x ∈ P.sutures,
    ((∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) →
      ∀ y ∈ connectedComponentIn P.sutures x, φ y = -1) ∧
    ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
      ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t))
  band : ∀ x ∈ P.sutures, ∃ U : ℝ → ℝ, ContinuousOn U (Icc (-δ) δ) ∧
    MonotoneOn U (Icc (-δ) δ) ∧ U 0 = 0 ∧
    (o x = 0 → ∀ t ∈ Icc (-δ) 0, U t = 0) ∧ (o x = 1 → ∀ t ∈ Icc 0 δ, U t = 0) ∧
    (∀ t ∈ Icc (-δ) δ, δ / 4 ≤ |t| → ∃ n : ℤ, U t = n) ∧
    ∀ y ∈ connectedComponentIn P.sutures x, ∀ t ∈ Icc (-δ) δ,
      φ (e (y, t)) = φ y * (Circle.exp (2 * π * U t) : ℂ)
  cleared : ∀ W ⊆ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}, ∀ s : ℝ,
    (∀ x ∈ W, W ∈ 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x) → (closure W \ W).Nonempty →
    (∀ x ∈ closure W \ W, δ / 2 < |P.sign x|) →
    ¬ ∀ x ∈ closure W \ W, φ x = 1 ∧
      ∀ᶠ y in 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x, y ∈ W ↔ 0 < s * (φ y).im

end Canon.Sutured.Piece

end

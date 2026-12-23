/-
Control of the curvature of the present metric of a history from a lower bound and the volume.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory

/-!
# Curvature control of a history

The parabolic estimate that the long-time argument asks of a bubbling-off solution: a ball of
radius `r ≤ r̄ √t` at the present time `t` with curvature at least `-r⁻²` and volume at least
`w r³` controls the curvature backwards in time near each point of the ball of a quarter of the
radius, unless that point is near a new cap, where the derivatives are bounded directly.

* `Riemannian.Surgery.History.HasCurvatureControl`: the estimate for one volume ratio `w`.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.History

universe u

variable {S : Stage.{u}} [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]

/-- A ball of radius `r ≤ r̄ √t` at the present time `t` on which the curvature is at least `-r⁻²`
and whose volume is at least `w r³` gives for each `y` in the ball of radius `r / 4`: either the
points at distance less than `r / 12` from `y` exist back to `t - τ r²` with `R ≤ B r⁻²` along
them, or the derivatives of order `m ≤ k` of the curvature at `y` are at most `K m r^{-4-2m}`. -/
def HasCurvatureControl (H : History S) (k : ℕ) (w rbar τ B : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ rbar * √S.finish →
    Geometrisation.CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
      (Ici (-(r ^ 2)⁻¹)) →
    w * r ^ 3 ≤
      (Riemannian.volumeMeasure (S.metric S.finish)).real
        (Riemannian.ball (S.metric S.finish) x r) →
    ∀ y ∈ Riemannian.ball (S.metric S.finish) x (r / 4),
      (∀ z ∈ Riemannian.ball (S.metric S.finish) y (r / 12),
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) ∨
      ∀ m ≤ k, Global.derivSq (S.metric S.finish) m y ≤ K m * (r ^ (4 + 2 * m))⁻¹

end Riemannian.Surgery.History

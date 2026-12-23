/-
The structure of three-dimensional kappa solutions, without hypotheses.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.BoundedCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.Sequence
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.NotPositive
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Trichotomy

/-!
# The structure of three-dimensional kappa solutions

Cylinder rigidity bounds the curvature of ancient limits, so pointed solutions are precompact, and
precompactness with rigidity gives the derivative bounds and the canonical neighbourhoods.

* `Riemannian.KappaSolutions.hasPrecompactness`: precompactness.
* `Riemannian.KappaSolutions.exists_derivative_bounds_three`: `|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²`.
* `Riemannian.KappaSolutions.exists_isCanonicalAt_three`: canonical neighbourhoods.
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

/-- **Precompactness.** Pointed oriented three-dimensional kappa solutions with scalar curvature
one at the base points have subsequences converging to kappa solutions. -/
theorem hasPrecompactness (κ : ℝ) : HasPrecompactness.{u} κ := by
  intro M _ _ _ _ _ _ _ g x hsol
  exact hasPrecompactness_of_scal_le (fun H _ _ _ _ _ _ _ h hflow hc hnn hmono hncol =>
    exists_scal_le_of_ancient (hasCylinderRigidity κ) (hsol 0).kappa_pos hflow hc hnn hmono hncol)
    M g x hsol

/-- **Derivative bounds.** For one constant `C(κ)`, `|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²` on every
oriented connected three-dimensional kappa solution. -/
theorem exists_derivative_bounds_three (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)),
      IsKappaSolution κ g → Manifold.IsOrientableB (𝓡 3) M → ∀ t ≤ 0, ∀ x,
        Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) x ≤
            C * Global.scal (g t) x ^ 3 ∧
          |Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x| ≤
            C * Global.scal (g t) x ^ 2 :=
  exists_derivative_bounds (hasPrecompactness κ)

/-- **Canonical neighbourhoods.** For every `ε` there is `C(ε, κ)` such that every point of every
oriented connected three-dimensional kappa solution has a canonical neighbourhood with these
parameters. -/
theorem exists_isCanonicalAt_three (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)),
      IsKappaSolution κ g → Manifold.IsOrientableB (𝓡 3) M → ∀ t ≤ 0, ∀ x,
        Surgery.IsCanonicalAt (g t) ε C x :=
  exists_isCanonicalAt (hasPrecompactness κ) (hasPrecompactness κ) (hasCylinderRigidity κ) hε

end Riemannian.KappaSolutions

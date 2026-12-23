/-
The Ricci curvature along a curve.
-/
import Canon.Lemmas.Riemannian.Geodesic.Transport

/-!
# The Ricci curvature along a curve

The proofs on geodesics use the function `Riemannian.ricciAlong g γ` of the time.  At the time `s`
it is the value of the official Ricci tensor `Riemannian.ricciTensor g` on the velocity of `γ`.

## Main result

* `Published3.Links.RicciAlong.ricciAlong_eq_ricciTensor`: the two agree.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace Published3.Links.RicciAlong

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **The Ricci curvature along a curve** `γ` that is differentiable at the time `s` is the value of
the official Ricci tensor at `γ s` on the velocity. -/
theorem ricciAlong_eq_ricciTensor {γ : ℝ → M} {s : ℝ}
    {γ' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace (𝓡 n) (γ s)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ s γ') :
    ricciAlong g γ s = ricciTensor g (γ s) (γ' (1 : ℝ)) (γ' (1 : ℝ)) := by
  rw [ricciAlong, h.mfderiv]
  rfl

end Published3.Links.RicciAlong

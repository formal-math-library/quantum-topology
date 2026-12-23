/-
The width inequality along a Ricci flow of a closed three-manifold.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalEstimate
import Canon.Lemmas.Riemannian.Surgery.Width.HopfSphere
import Canon.Lemmas.Riemannian.Surgery.Width.Inequality

/-!
# The width decreases along a Ricci flow

At a critical map of the perturbed energy of small entropy the curvature density is bounded by
the square of the energy density, so its Hopf density is small and the estimate of its time
derivative applies.  With the parameter trick this gives the upper right derivative of the width
of a class of maps of the 3-sphere: at most `-4 π - (κ / 2) W` where `κ` bounds the scalar
curvature below.

## Main results

* `Riemannian.Width.slope_classWidth_le`: the inequality for the width.
-/

open Bundle Complex Filter MeasureTheory Set
open scoped ContDiff Manifold Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {a b : ℝ}

/-- **The width inequality.**  Along a Ricci flow of a closed three-manifold whose scalar
curvature is at least `κ` at the time `t`, the upper right derivative there of the width of a class
that is not trivial is at most `-4 π - (κ / 2) W`. -/
theorem slope_classWidth_le (hT : IsTube (n := 3) ι r χ U) (hG : IsRicciFlowOn G (Icc a b))
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)} (hf : ¬ f.Nullhomotopic)
    {t κ : ℝ} (ht : t ∈ Ico a b) (hκ : ∀ x, κ ≤ Global.scal (G t) x) {s : ℝ}
    (hs : -4 * π - κ / 2 * classWidth (G t) ι r χ f < s) :
    ∀ᶠ u in 𝓝[>] t, slope (fun v => classWidth (G v) ι r χ f) t u ≤ s :=
  eventually_slope_classWidth_le hT hG
    (fun _ hη _ hp Λ R₀ => exists_limitTimeDeriv_le hT hG Subset.rfl hη hp Λ R₀) hf ht hκ hs

end Riemannian.Width

import Canon.Lemmas.Links3.Proofs.Riemannian.PerelmanPotential
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Riemannian.Entropy.CutoffDensity
import Canon.Published3.Riemannian.PerelmanEntropy

/-!
# Perelman's entropy on a Riemannian manifold

The proofs about Ricci flow write the integrand of Perelman's entropy in the density `u`, the
official one is written in the potential `f` with `u = (4πτ)^(-n/2) e^(-f)`. For a positive density
of class `C¹` and a positive scale the integrands agree, and so do the entropies.

## Main results

* `Published3.Links.PerelmanEntropy.gradInner_eq`: the squared norm of the gradient.
* `Published3.Links.PerelmanEntropy.entropyDensity_eq`: the integrand.
* `Published3.Links.PerelmanEntropy.entropy_eq`: the entropy.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Links.PerelmanEntropy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {u : M → ℝ} {τ : ℝ}

/-- The squared norm of the gradient of a function at a point. -/
theorem gradInner_eq (f : M → ℝ) (x : M) :
    Riemannian.Global.gradInner g f f x = Published3.Riemannian.gradientNormSqAt g f x := by
  have hg := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  refine (PerelmanPotential.gradInner_self_eq hg hy _).trans (DFunLike.congr_fun (?_ : _ = _) _)
  rw [Published3.Riemannian.gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]

/-- The squared gradient of the potential of a density, in terms of the density. -/
theorem gradInner_densityPotential (hτ : 0 < τ) {x : M} (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 u x)
    (h0 : 0 < u x) :
    Riemannian.Global.gradInner g (Riemannian.densityPotential n u τ)
      (Riemannian.densityPotential n u τ) x = Riemannian.Global.gradInner g u u x / u x ^ 2 := by
  have hc : (4 * Real.pi * τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hd : DifferentiableAt ℝ (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) :=
    ContDiffAt.differentiableAt (n := 1) (by
      simpa [contDiffWithinAt_univ, chartAt_self_eq, Function.comp_def] using
        (contMDiffAt_iff.1 hu).2) one_ne_zero
  have hl : HasDerivAt (fun r : ℝ => -Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * r)) (-(u x)⁻¹)
      ((u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x)) := by
    rw [Function.comp_apply, (chartAt _ x).left_inv (mem_chart_source _ x)]
    refine (((hasDerivAt_id' (u x)).const_mul _).log (mul_ne_zero hc h0.ne')).neg.congr_deriv ?_
    rw [mul_one, div_mul_cancel_left₀ hc]
  refine (_root_.Riemannian.Coord.gradInner_of_pd_eq
    (_root_.Riemannian.Coord.pd_comp_hasDerivAt hd hl)).trans ?_
  rw [neg_sq, inv_pow, div_eq_inv_mul]
  rfl

/-- **The integrand of the entropy** at a point where the density is positive and of class `C¹`. -/
theorem entropyDensity_eq (hτ : 0 < τ) {x : M} (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 u x)
    (h0 : 0 < u x) :
    Riemannian.Global.entropyDensity g τ u x = Published3.Riemannian.entropyDensity g u τ x := by
  have h4 : 0 < 4 * Real.pi * τ := by positivity
  rw [_root_.Riemannian.Global.entropyDensity, Riemannian.entropyDensity, ← gradInner_eq,
    gradInner_densityPotential g hτ hu h0, scal_eq_scalarCurvatureAt, Riemannian.densityPotential,
    Real.log_mul (Real.rpow_pos_of_pos h4 _).ne' h0.ne', Real.log_rpow h4]
  field_simp
  ring

/-- **The entropy** of a positive density of class `C¹`. -/
theorem entropy_eq [MeasurableSpace M] [BorelSpace M] (hτ : 0 < τ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 u) (h0 : ∀ x, 0 < u x) :
    Riemannian.Global.entropy g τ u = Published3.Riemannian.entropy g u τ :=
  MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
    entropyDensity_eq g hτ (hu x) (h0 x))

end Published3.Links.PerelmanEntropy

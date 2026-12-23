import Canon.Lemmas.Links3.Proofs.Riemannian.PerelmanEntropy
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy
import Canon.Published3.Riemannian.SquareRootEntropy

/-!
# Perelman's entropy in the square root of the density

The proofs about Ricci flow also write Perelman's entropy as a functional of the square root of the
density.  It is the official functional, for every function.

## Main results

* `Published3.Links.PerelmanEntropy.entropySqDensity_eq`: the integrand.
* `Published3.Links.PerelmanEntropy.entropySq_eq`: the entropy.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Links.PerelmanEntropy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (τ : ℝ) (w : M → ℝ)

/-- **The integrand of the entropy** in the square root of the density. -/
theorem entropySqDensity_eq (x : M) :
    Riemannian.Global.entropySqDensity g τ w x =
      Published3.Riemannian.sqrtEntropyDensity g w τ x := by
  rw [_root_.Riemannian.Global.entropySqDensity, gradInner_eq, scal_eq_scalarCurvatureAt,
    Real.negMulLog, Published3.Riemannian.sqrtEntropyDensity]
  ring

/-- **The entropy** in the square root of the density. -/
theorem entropySq_eq [MeasurableSpace M] [BorelSpace M] :
    Riemannian.Global.entropySq g τ w = Published3.Riemannian.sqrtEntropy g w τ :=
  congrArg (MeasureTheory.integral _) (funext (entropySqDensity_eq g τ w))

end Published3.Links.PerelmanEntropy

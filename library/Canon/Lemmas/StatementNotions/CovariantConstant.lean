/-
A constant comes out of the covariant derivatives of the prequantum line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalFrame

/-!
# Constants and covariant derivatives

* `StatementNotions.cov_const_mul`: a constant comes out of a covariant derivative.
-/

open FurtherTheory.Faithful QuantumRep.SUn
open scoped Manifold

noncomputable section

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- A constant comes out of a covariant derivative, also where the function has no derivative. -/
theorem cov_const_mul {k : ℕ+} (z : ℂ) (f : IrrTotal Q → ℂ) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (fun q => z * f q) p v = z * Q.cov k f p v := by
  have h1 : ∀ {w : ℂ} {f : IrrTotal Q → ℂ}, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p →
      MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q => w * f q) p := fun {w f} hf =>
    ((ContinuousLinearMap.mul ℝ ℂ w).hasMFDerivAt.comp p hf.hasMFDerivAt).mdifferentiableAt
  by_cases hf : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p
  · exact covDeriv_const_mul Q.θ k z hf v
  obtain rfl | hz := eq_or_ne z 0
  · have h2 : Q.cov k (fun q => 0 * (0 : IrrTotal Q → ℂ) q) p v = _ :=
      covDeriv_const_mul Q.θ k 0 (mdifferentiableAt_const (c := (0 : ℂ))) v
    simp only [zero_mul] at h2 ⊢
    exact h2
  · have h2 : ¬ MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q => z * f q) p := fun h =>
      hf (by simpa [hz] using h1 (w := z⁻¹) h)
    simp only [QuantumModuli.cov, covDeriv, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt h2]
    change (0 : ℂ) + _ = z * (0 + _)
    ring

end StatementNotions

end

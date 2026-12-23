/-
Twist against length for a differentiable family of periodic strips.
-/
import Canon.Lemmas.Teichmuller.Penner.WPAxis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Twist against length for a differentiable family

The vectors of a periodic strip and the deck element of its closed geodesic vary differentiably
in a parameter. The frame pairings along one period then add up to half the derivative of the
geodesic's length, and the logarithmic variations entering a triangle are the derivatives of the
logarithms of the lambda lengths.
-/

namespace Teichmuller.Penner

open Matrix Real

/-- The derivative of the logarithm of a lambda length. -/
theorem hasDerivAt_log_abs_det {u v : ℝ → Fin 2 → ℝ} {δu δv : Fin 2 → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (δu i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (δv i) t) (h : det (of ![u t, v t]) ≠ 0) :
    HasDerivAt (fun s => log |det (of ![u s, v s])|)
      ((det (of ![δu, v t]) + det (of ![u t, δv])) / det (of ![u t, v t])) t := by
  simp only [det_pair, log_abs] at h ⊢
  have hd := ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  exact (hd.congr_deriv (by ring)).log h

/-- The variation of a vector carried by a varying matrix. -/
theorem hasDerivAt_smul_mulVec {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {v : ℝ → Fin 2 → ℝ} {δv : Fin 2 → ℝ} {t : ℝ} (a : ℝ)
    (hM : ∀ i j, HasDerivAt (fun u => M u i j) (M' i j) t)
    (hv : ∀ i, HasDerivAt (fun u => v u i) (δv i) t) (i : Fin 2) :
    HasDerivAt (fun u => (a • (M u *ᵥ v u)) i) ((a • (M' *ᵥ v t + M t *ᵥ δv)) i) t := by
  simp only [Pi.smul_apply, Pi.add_apply, mulVec_pair, smul_eq_mul]
  exact ((((hM i 0).mul (hv 0)).add ((hM i 1).mul (hv 1))).const_mul a).congr_deriv (by ring)

end Teichmuller.Penner

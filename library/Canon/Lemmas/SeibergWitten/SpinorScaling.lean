/-
Spinors times complex numbers of modulus one.
-/
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# Spinors times complex numbers of modulus one

For the complex structure of a unit vector, a complex number of modulus one acts on spinors by
isometries, and one that fixes a non-zero spinor is one.

## Main results

* `SeibergWitten.norm_spinorSMul`: the action preserves the norm.
* `SeibergWitten.eq_one_of_spinorSMul_eq_self`: the action is free.
-/

open Quaternion

namespace SeibergWitten

/-- For a unit vector `n`, multiplication of a spinor by a complex number of modulus one, for
the complex structure of `n`, preserves the norm. -/
theorem norm_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (ψ : ℍ[ℝ]) : ‖spinorSMul n z ψ‖ = ‖ψ‖ := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hq : ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ = 1 := by
    have h2 : ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ * ‖((z.re : ℍ[ℝ]) - z.im • imQ n)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      linear_combination h1 + z.im ^ 2 * hn
    nlinarith [norm_nonneg ((z.re : ℍ[ℝ]) - z.im • imQ n)]
  unfold spinorSMul
  rw [norm_mul, hq, mul_one]

/-- A unit complex number which fixes a non-zero spinor is one. -/
theorem eq_one_of_spinorSMul_eq_self {n : Fin 3 → ℝ} {w : ℂ} (hw : ‖w‖ = 1) {ψ : ℍ[ℝ]}
    (hψ : ψ ≠ 0) (h : spinorSMul n w ψ = ψ) : w = 1 := by
  have h1 : ((w.re : ℍ[ℝ]) - w.im • imQ n) = 1 := mul_left_cancel₀ hψ (by simpa [spinorSMul] using h)
  have hre : w.re = 1 := by
    simpa [imQ_re] using congrArg (fun q : ℍ[ℝ] => q.re) h1
  have him : w.im = 0 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply, hre] at this
    nlinarith
  exact Complex.ext (by simp [hre]) (by simp [him])

end SeibergWitten

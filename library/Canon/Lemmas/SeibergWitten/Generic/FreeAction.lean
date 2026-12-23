/-
Unit numbers act freely on spinors.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.Tactic

/-!
# Unit numbers act freely on spinors

A unit number which fixes a spinor other than zero is one.
-/

open scoped Quaternion

namespace SeibergWitten

/-- A unit complex number which fixes a non-zero spinor is one. -/
theorem eq_one_of_spinorSMul_eq_self {n : Fin 3 → ℝ} {w : ℂ} (hw : ‖w‖ = 1) {ψ : ℍ[ℝ]}
    (hψ : ψ ≠ 0) (h : spinorSMul n w ψ = ψ) : w = 1 := by
  have h1 : ((w.re : ℍ[ℝ]) - w.im • imQ n) = 1 :=
    mul_left_cancel₀ hψ (by simpa [spinorSMul] using h)
  have hre : w.re = 1 := by
    simpa [imQ_re] using congrArg (fun q : ℍ[ℝ] => q.re) h1
  have him : w.im = 0 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply, hre] at this
    nlinarith
  exact Complex.ext (by simp [hre]) (by simp [him])

end SeibergWitten

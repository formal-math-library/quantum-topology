/-
The spinors of the sections of the line bundle in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Spinors of sections in a tube

In a linear tube the spinors `σ` with `v σ = σ n` are the values of `orbitSpinor`. Sections with zeros
along the orbit have the phases `exp (2 π i k t / l)`.

## Main results

* `SeibergWitten.VortexSurface.imQ_mul_orbitSpinor`: the line bundle.
* `SeibergWitten.VortexSurface.spinorSMul_orbitSpinor`: its complex structure.
-/

open Complex
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The length of the spinor of a section. -/
theorem norm_orbitSpinor (z : ℂ) : ‖orbitSpinor z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq ‖orbitSpinor z‖,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, normSq_apply]
  simp [orbitSpinor]
  ring

/-- Multiples of the spinor of a section. -/
theorem smul_orbitSpinor (c : ℝ) (z : ℂ) : c • orbitSpinor z = orbitSpinor (c * z) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · exact (Quaternion.re_smul _ _).trans (mul_zero c)
  · exact (Quaternion.imI_smul _ _).trans (mul_zero c)
  · exact (Quaternion.imJ_smul _ _).trans (re_ofReal_mul c z).symm
  · exact (Quaternion.imK_smul _ _).trans ((mul_neg c z.im).trans (by rw [← im_ofReal_mul]; rfl))

/-- Spinors of sections in a tube. -/
theorem imQ_mul_orbitSpinor (z : ℂ) :
    imQ ![1, 0, 0] * orbitSpinor z = orbitSpinor z * imQ ![-1, 0, 0] := by
  have h : (orbitSpinor z).re = 0 ∧ (orbitSpinor z).imI = 0 := ⟨rfl, rfl⟩
  ext <;> simp [h.1, h.2, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The complex numbers act on the spinors of sections by multiplication. -/
theorem spinorSMul_orbitSpinor (c z : ℂ) :
    spinorSMul ![-1, 0, 0] c (orbitSpinor z) = orbitSpinor (c * z) := by
  have h (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
      (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [spinorSMul, h, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The phases of sections along an orbit have length one. -/
theorem norm_phase (k : ℤ) (t l : ℝ) : ‖exp (2 * Real.pi * I * k * t / l)‖ = 1 := by
  rw [show 2 * Real.pi * I * k * t / l = ((2 * Real.pi * k * t / l : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- The phases of sections along an orbit are periodic. -/
theorem phase_add (k : ℤ) (t : ℝ) {l : ℝ} (hl : l ≠ 0) :
    exp (2 * Real.pi * I * k * (t + l : ℝ) / l) = exp (2 * Real.pi * I * k * t / l) := by
  rw [← (exp_periodic.int_mul k) (2 * Real.pi * I * k * t / l)]
  have : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  congr 1
  push_cast
  field_simp

/-- The phases of sections along an orbit are smooth. -/
theorem contDiff_phase (k : ℤ) (l : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => exp (2 * Real.pi * I * k * t / l) :=
  ((contDiff_const.mul ofRealCLM.contDiff).div_const _).cexp

end SeibergWitten.VortexSurface

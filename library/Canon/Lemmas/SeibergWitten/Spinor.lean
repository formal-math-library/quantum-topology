/-
Linearity of the quaternionic spinor operations.
-/
import Canon.SeibergWitten.Spinor

/-!
# Linearity of the spinor operations

Additivity and homogeneity of Clifford multiplication, of the complex scalars and of the Hermitian
scalar product on quaternionic spinors, and the closed formula for the polarised quadratic map.
-/

open Quaternion

namespace SeibergWitten

theorem imQ_re (v : Fin 3 → ℝ) : (imQ v).re = 0 := rfl

theorem imQ_imI (v : Fin 3 → ℝ) : (imQ v).imI = v 0 := rfl

theorem imQ_imJ (v : Fin 3 → ℝ) : (imQ v).imJ = v 1 := rfl

theorem imQ_imK (v : Fin 3 → ℝ) : (imQ v).imK = v 2 := rfl

theorem imQ_add (v w : Fin 3 → ℝ) : imQ (v + w) = imQ v + imQ w := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

theorem imQ_smul (c : ℝ) (v : Fin 3 → ℝ) : imQ (c • v) = c • imQ v := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The polarised quadratic map is minus one half of `i` times the imaginary part of the
Hermitian product `⟨c(v) ψ, φ⟩`. -/
theorem quadraticPolar_eq (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ φ v =
      -(1 / 2) * Complex.I * ((spinorInner n (clifford v ψ) φ).im : ℂ) := by
  apply Complex.ext
  · simp [quadraticPolar, quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    ring
  · simp [quadraticPolar, quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    ring

theorem clifford_add_left (v w : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    clifford (v + w) ψ = clifford v ψ + clifford w ψ := by
  simp [clifford, imQ_add, add_mul]

theorem clifford_smul_left (c : ℝ) (v : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    clifford (c • v) ψ = c • clifford v ψ := by
  simp [clifford, imQ_smul]

theorem clifford_add (v : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    clifford v (ψ + φ) = clifford v ψ + clifford v φ := by
  simp [clifford, mul_add]

theorem clifford_smul (c : ℝ) (v : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    clifford v (c • ψ) = c • clifford v ψ := by
  simp [clifford]

theorem spinorSMul_add (n : Fin 3 → ℝ) (z : ℂ) (ψ φ : ℍ[ℝ]) :
    spinorSMul n z (ψ + φ) = spinorSMul n z ψ + spinorSMul n z φ := by
  simp [spinorSMul, add_mul]

theorem spinorSMul_smul (n : Fin 3 → ℝ) (z : ℂ) (c : ℝ) (ψ : ℍ[ℝ]) :
    spinorSMul n z (c • ψ) = c • spinorSMul n z ψ := by
  simp [spinorSMul]

theorem spinorInner_add_left (n : Fin 3 → ℝ) (ψ ψ' φ : ℍ[ℝ]) :
    spinorInner n (ψ + ψ') φ = spinorInner n ψ φ + spinorInner n ψ' φ := by
  apply Complex.ext <;> simp [spinorInner, add_mul]

theorem spinorInner_smul_left (n : Fin 3 → ℝ) (c : ℝ) (ψ φ : ℍ[ℝ]) :
    spinorInner n (c • ψ) φ = c * spinorInner n ψ φ := by
  apply Complex.ext <;> simp [spinorInner]

theorem spinorInner_add_right (n : Fin 3 → ℝ) (ψ φ φ' : ℍ[ℝ]) :
    spinorInner n ψ (φ + φ') = spinorInner n ψ φ + spinorInner n ψ φ' := by
  apply Complex.ext <;> simp [spinorInner, mul_add, spinorSMul_add]

theorem spinorInner_smul_right (n : Fin 3 → ℝ) (c : ℝ) (ψ φ : ℍ[ℝ]) :
    spinorInner n ψ (c • φ) = c * spinorInner n ψ φ := by
  apply Complex.ext <;> simp [spinorInner, spinorSMul_smul]

end SeibergWitten

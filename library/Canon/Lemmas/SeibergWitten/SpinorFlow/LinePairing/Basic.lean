/-
First lemmas: products of spinors of the two lines.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrderHomotopy
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Products of spinors of the two lines: first lemmas
-/

open Complex Filter Set Topology
open SeibergWitten.LargeField (alphaPart betaPart star_imQ)
open scoped ComplexConjugate Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {v n v' n' : Fin 3 → ℝ} {φ ψ a b : ℍ[ℝ]}

/-- The product with a spinor of another line. -/
theorem spinorInner_eq_zero (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hφ : imQ v * φ = φ * imQ n)
    (hψ : imQ v * ψ = -(ψ * imQ n)) : spinorInner n φ ψ = 0 ∧ spinorInner n ψ φ = 0 := by
  have h1 : imQ v * (φ * imQ n) = φ * imQ n * imQ n := by rw [← mul_assoc, hφ]
  have h2 : imQ v * (ψ * imQ n) = -(ψ * imQ n * imQ n) := by rw [← mul_assoc, hψ, neg_mul]
  rw [spinorInner_eq_spinorQuotient, spinorInner_eq_spinorQuotient, LargeField.spinorQuotient,
    LargeField.spinorQuotient, real_inner_comm φ ψ, real_inner_comm φ (ψ * imQ n),
    inner_eq_zero_of_lines hv hn hφ hψ, inner_eq_zero_of_lines hv hn h1 hψ,
    inner_eq_zero_of_lines hv hn hφ h2, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The product with a unit spinor of the line `v φ = φ n` gives the part in this line. -/
theorem spinorSMul_spinorInner_eq_alphaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hφ : imQ v * φ = φ * imQ n) (h1 : ‖φ‖ = 1) (χ : ℍ[ℝ]) :
    spinorSMul n (spinorInner n χ φ) φ = alphaPart v n χ := by
  have h2 : spinorInner n χ φ = spinorInner n (alphaPart v n χ) φ := by
    conv_lhs => rw [← LargeField.alphaPart_add_betaPart v n χ]
    rw [← spinorForm_apply, map_add, spinorForm_apply, spinorForm_apply,
      (spinorInner_eq_zero hv hn hφ (LargeField.imQ_mul_betaPart hv hn)).2, add_zero]
  rw [h2, spinorInner_eq_spinorQuotient]
  exact LargeField.spinorSMul_spinorQuotient hn hφ (LargeField.imQ_mul_alphaPart hv hn) h1

/-- The product with a unit spinor of the line `v ψ = -ψ n` gives the part in this line. -/
theorem spinorSMul_spinorInner_eq_betaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hψ : imQ v * ψ = -(ψ * imQ n)) (h1 : ‖ψ‖ = 1) (χ : ℍ[ℝ]) :
    spinorSMul n (spinorInner n χ ψ) ψ = betaPart v n χ := by
  have h2 : spinorInner n χ ψ = spinorInner n (betaPart v n χ) ψ := by
    conv_lhs => rw [← LargeField.alphaPart_add_betaPart v n χ]
    rw [← spinorForm_apply, map_add, spinorForm_apply, spinorForm_apply,
      (spinorInner_eq_zero hv hn (LargeField.imQ_mul_alphaPart hv hn) hψ).1, zero_add]
  rw [h2]
  exact spinorSMul_spinorInner_self hn hψ h1 (LargeField.imQ_mul_betaPart hv hn)

end SeibergWitten.SpinorFlow

import Canon.NumberTheory.ComplexMultiplication.CMType
import Mathlib.Analysis.Complex.IsIntegral

noncomputable section

open NumberField Complex IntermediateField
open scoped TensorProduct

namespace NT.Witnesses.NumberTheory.ComplexMultiplication.CMType

/-- The Gaussian field `ℚ(i) ⊆ ℂ`. -/
abbrev gaussianField : IntermediateField ℚ ℂ := ℚ⟮I⟯

instance : FiniteDimensional ℚ gaussianField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_rat_I

instance : NumberField gaussianField where

/-- `i` as an element of `ℚ(i)`. -/
def gaussianI : gaussianField := ⟨I, mem_adjoin_simple_self ℚ I⟩

theorem gaussianI_mul_self : gaussianI * gaussianI = -1 :=
  Subtype.ext (by simp [gaussianI])

/-- The inclusion `ι : ℚ(i) → ℂ`. -/
def gaussianEmbedding : gaussianField →+* ℂ := algebraMap gaussianField ℂ

theorem gaussianEmbedding_gaussianI : gaussianEmbedding gaussianI = I := rfl

/-- A complex embedding of `ℚ(i)` is determined by its value at `i`. -/
theorem ringHom_ext {ψ₁ ψ₂ : gaussianField →+* ℂ} (h : ψ₁ gaussianI = ψ₂ gaussianI) :
    ψ₁ = ψ₂ := by
  have key : ψ₁.toRatAlgHom = ψ₂.toRatAlgHom := by
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  exact RingHom.ext fun x => AlgHom.congr_fun key x

/-- A complex embedding of `ℚ(i)` sends `i` to `±i`. -/
theorem apply_gaussianI (ψ : gaussianField →+* ℂ) : ψ gaussianI = I ∨ ψ gaussianI = -I := by
  have h : (ψ gaussianI - I) * (ψ gaussianI + I) = 0 := by
    have := congrArg ψ gaussianI_mul_self
    rw [map_mul, map_neg, map_one] at this
    linear_combination this - I_mul_I
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem conjugate_apply_gaussianI (ψ : gaussianField →+* ℂ) :
    ComplexEmbedding.conjugate ψ gaussianI = (starRingEnd ℂ) (ψ gaussianI) :=
  ComplexEmbedding.conjugate_coe_eq ψ gaussianI

/-- The CM type `Φ = {ι}` of the Gaussian field `ℚ(i)`. -/
def gaussianCMType : CMType gaussianField where
  carrier := {gaussianEmbedding}
  conjugate_mem_iff ψ := by
    rw [Finset.mem_singleton, Finset.mem_singleton]
    have hI : (-I : ℂ) ≠ I := fun h => I_ne_zero (by linear_combination -h / 2)
    rcases apply_gaussianI ψ with h | h
    · have hψ : ψ = gaussianEmbedding := ringHom_ext (h.trans gaussianEmbedding_gaussianI.symm)
      refine ⟨fun hc => absurd ?_ hI, fun hn => absurd hψ hn⟩
      have := congrArg (· gaussianI) hc
      simp only [conjugate_apply_gaussianI, h, conj_I, gaussianEmbedding_gaussianI] at this
      exact this
    · refine ⟨fun _ hψ => hI (by rw [← h, hψ, gaussianEmbedding_gaussianI]), fun _ => ?_⟩
      exact ringHom_ext (by rw [conjugate_apply_gaussianI, h, map_neg, conj_I, neg_neg,
        gaussianEmbedding_gaussianI])

theorem tmul_gaussianI_mul_self :
    ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) * ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) = -1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, gaussianI_mul_self, TensorProduct.tmul_neg,
    Algebra.TensorProduct.one_def]

/-- The Deligne homomorphism `h_Φ` of `Φ = {ι}` on `ℚ(i)`: the `ℝ`-algebra map
`ℂ → ℝ ⊗_ℚ ℚ(i)`, `i ↦ 1 ⊗ i`. -/
def gaussianDeligneHom : gaussianCMType.DeligneHom where
  toAlgHom := Complex.liftAux ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) tmul_gaussianI_mul_self
  realBaseChange_comp φ hφ := by
    rw [show gaussianCMType.carrier = {gaussianEmbedding} from rfl, Finset.mem_singleton] at hφ
    subst hφ
    refine Complex.algHom_ext ?_
    rw [AlgHom.comp_apply, Complex.liftAux_apply_I, AlgHom.id_apply]
    simp [ComplexEmbedding.realBaseChange, gaussianEmbedding_gaussianI]

end NT.Witnesses.NumberTheory.ComplexMultiplication.CMType


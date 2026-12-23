import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Equivalence
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Generated
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq

/-!
# Monoidal equivalences among free orthogonal quantum groups and `SU_q(2)`

The free orthogonal quantum groups of two admissible matrices with the same ratio `Tr(F* F)/c`
are monoidally equivalent, and so are `O⁺(F)` and `SU_q(2)` for the parameter `q` of `F`.
-/

noncomputable section

namespace FreeOrth

open Matrix CompactMatrixQuantumGroup

variable {n n' : ℕ}

/-- Free orthogonal quantum groups of nonempty admissible matrices with the same ratio are
monoidally equivalent. -/
theorem isMonoidallyEquivalent_freeOrthogonal_of_neZero [NeZero n] [NeZero n'] {F : GL (Fin n) ℂ}
    {F' : GL (Fin n') ℂ} {c c' : ℝ} (hF : IsAdmissibleParameter F c)
    (hF' : IsAdmissibleParameter F' c')
    (h : ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace.re / c =
      ((F' : Matrix (Fin n') (Fin n') ℂ)ᴴ * (F' : Matrix (Fin n') (Fin n') ℂ)).trace.re / c') :
    IsMonoidallyEquivalent (freeOrthogonal F) (freeOrthogonal F') := by
  have hc : c ≠ 0 := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF
  have hc' : c' ≠ 0 := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F'.isUnit) hF'
  obtain ⟨z, hz, hzF⟩ := CupData.exists_ofAdmissible_mat (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  obtain ⟨z', hz', hzF'⟩ :=
    CupData.exists_ofAdmissible_mat (F' : Matrix (Fin n') (Fin n') ℂ) c' hc' hF'
  exact EquivData.isMonoidallyEquivalent
    { model := isTLModel_freeOrthogonal hc hz hF hzF
      model' := isTLModel_freeOrthogonal hc' hz' hF' hzF'
      gen := fun V => isGenerated_wordPow_freeOrthogonal hc hz hF hzF V.mat_mem_unitary V.comul_mat
      gen' := fun V =>
        isGenerated_wordPow_freeOrthogonal hc' hz' hF' hzF' V.mat_mem_unitary V.comul_mat
      beta_eq := (CupData.ofAdmissible_beta_eq_iff hc hc' hF hF').2 h }

/-- Free orthogonal quantum groups of admissible matrices with the same ratio are monoidally
equivalent. -/
theorem isMonoidallyEquivalent_freeOrthogonal (hn : 2 ≤ n) (hn' : 2 ≤ n') {F : GL (Fin n) ℂ}
    {F' : GL (Fin n') ℂ} {c c' : ℝ} (hF : IsAdmissibleParameter F c)
    (hF' : IsAdmissibleParameter F' c')
    (h : ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace.re / c =
      ((F' : Matrix (Fin n') (Fin n') ℂ)ᴴ * (F' : Matrix (Fin n') (Fin n') ℂ)).trace.re / c') :
    IsMonoidallyEquivalent (freeOrthogonal F) (freeOrthogonal F') :=
  have : NeZero n := ⟨by omega⟩
  have : NeZero n' := ⟨by omega⟩
  isMonoidallyEquivalent_freeOrthogonal_of_neZero hF hF' h

/-- The squared Hilbert–Schmidt norm of the matrix of `SU_q(2)`. -/
theorem trace_suqMat (q : ℝ) : ((suqMat q)ᴴ * suqMat q).trace.re = 1 + q⁻¹ ^ 2 := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]
  simp [suqMat, Fin.sum_univ_two]
  ring

/-- `O⁺(F)` is monoidally equivalent to `SU_q(2)` for its parameter `q`. -/
theorem isMonoidallyEquivalent_SUq (hn : 2 ≤ n) {F : GL (Fin n) ℂ} {c q : ℝ}
    (hF : IsAdmissibleParameter F c) (hq : IsDeformationParameter F c q) :
    IsMonoidallyEquivalent (freeOrthogonal F) (SUq q hq.2.1) := by
  have : NeZero n := ⟨by omega⟩
  have hc : c ≠ 0 := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF
  have hq0 : -q⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hq.2.1)
  obtain ⟨z, hz, hzF⟩ := CupData.exists_ofAdmissible_mat (F : Matrix (Fin n) (Fin n) ℂ) c hc hF
  obtain ⟨z', hz', hzq⟩ :=
    CupData.exists_ofAdmissible_mat (suqMat q) (-q⁻¹) hq0 (suqMat_mul_map_star q)
  exact EquivData.isMonoidallyEquivalent
    { model := isTLModel_freeOrthogonal hc hz hF hzF
      model' := isTLModel_SUq hq.2.1 hz' hzq
      gen := fun V => isGenerated_wordPow_freeOrthogonal hc hz hF hzF V.mat_mem_unitary V.comul_mat
      gen' := fun V => isGenerated_wordPow_SUq hq.2.1 hz' hzq V.mat_mem_unitary V.comul_mat
      beta_eq := by
        refine (CupData.ofAdmissible_beta_eq_iff hc hq0 hF (suqMat_mul_map_star q)).2 ?_
        have e := hq.2.2
        rw [neg_div] at e
        have hq' := hq.2.1
        rw [trace_suqMat]
        calc _ = -(q + q⁻¹) := by rw [e, neg_neg]
          _ = _ := by field_simp }

/-- The sign of the parameter is opposite to the sign of the constant. -/
theorem mul_neg_of_isDeformationParameter (hn : 2 ≤ n) {F : GL (Fin n) ℂ} {c q : ℝ}
    (hF : IsAdmissibleParameter F c) (hq : IsDeformationParameter F c q) : q * c < 0 := by
  have : NeZero n := ⟨by omega⟩
  have hc : c ≠ 0 := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF
  have hT : 0 < ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace.re :=
    (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 hc)).trans_le (card_mul_abs_le_trace hF)
  have hq0 := hq.2.1
  have e := hq.2.2
  set T := ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace.re
  have h₁ : (q + q⁻¹) * c = -T := by rw [e, div_mul_cancel₀ _ hc]
  have h₂ : (q + q⁻¹) * q = q ^ 2 + 1 := by field_simp
  have h : q * c * (q + q⁻¹) ^ 2 = -T * (q ^ 2 + 1) := by
    linear_combination (q + q⁻¹) * q * h₁ - T * h₂
  have hsq : 0 < (q + q⁻¹) ^ 2 := by
    rw [e]
    exact pow_two_pos_of_ne_zero (div_ne_zero (neg_ne_zero.2 hT.ne') hc)
  have hneg : q * c * (q + q⁻¹) ^ 2 < 0 := by
    rw [h]
    nlinarith [sq_nonneg q]
  exact neg_of_mul_neg_left (b := (q + q⁻¹) ^ 2) hneg hsq.le

end FreeOrth

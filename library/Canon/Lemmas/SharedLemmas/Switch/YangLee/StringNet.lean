import Canon.Lemmas.SharedLemmas.Switch.YangLee.Plaquettes
import Canon.Lemmas.LinearAlgebra.CommutingIdempotents
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The Yang-Lee string net is gapped and not Hermitian, on its own plaquette operators

The theorem `YangLee.yangLee_stringNet_gapped_not_hermitian` once more, with the plaquette operators
and the admissible labellings of `YangLee.StringNet` throughout.
-/

namespace YangLee

open StringNet SharedLemmas.GoldenNet

variable {L : ℕ} [NeZero L]

/-- The part of the theorem that does not mention Hermitian operators, for every parameter. -/
private theorem spectrum_hamiltonian (p : YangLeeNet.Param ℂ) (hL : 3 ≤ L) :
    (⨆ μ : ℂ, Module.End.eigenspace (hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = -(k : ℂ)) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1) (-(L : ℂ) ^ 2)) = 4 := by
  have hid := isIdempotentElem_plaquetteOperator (L := L) p (by omega)
  have hcomm := commute_plaquetteOperator p hL
  have hcard : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by simp [sq]
  rw [hamiltonian_one_sub]
  refine ⟨Module.End.iSup_eigenspace_neg_sum_idempotent hid hcomm, fun μ hμ => ?_, ?_⟩
  · rw [← hcard]
    exact Module.End.exists_nat_of_hasEigenvalue_neg_sum_idempotent hid hcomm hμ
  · have h := Module.End.eigenspace_neg_sum_idempotent_card hid hcomm
    rw [hcard, Nat.cast_pow] at h
    rw [h]
    exact finrank_fixed_plaquetteOperator p hL

/-- The Yang-Lee string-net Hamiltonian is gapped and not Hermitian: the theorem
`YangLee.yangLee_stringNet_gapped_not_hermitian`, proved on the plaquette operators themselves. -/
theorem yangLee_stringNet_gapped_not_hermitian_switched (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : ℂ)
    (hs : s = Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) :
    let H : ℂ → Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
      fun t => hamiltonian 1 t - ((L : ℂ) ^ 2) • 1
    ((∀ p : ZMod L × ZMod L, IsIdempotentElem (plaquetteOperator s p)) ∧
      (∀ p q : ZMod L × ZMod L, Commute (plaquetteOperator s p) (plaquetteOperator s q)) ∧
      (⨆ μ : ℂ, Module.End.eigenspace (H s) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = -(k : ℂ)) ∧
      Module.End.HasEigenvalue (H s) (-(L : ℂ) ^ 2) ∧
      Module.finrank ℂ (Module.End.eigenspace (H s) (-(L : ℂ) ^ 2)) = 4 ∧
      (Module.finrank ℂ (Module.End.eigenspace
          (H ((√Real.goldenRatio : ℝ) : ℂ)) (-(L : ℂ) ^ 2)) = 4 ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue (H ((√Real.goldenRatio : ℝ) : ℂ)) μ →
          -(L : ℝ) ^ 2 ≤ μ.re) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ → μ ≠ -(L : ℂ) ^ 2 →
        1 ≤ μ.re + (L : ℝ) ^ 2) ∧
    (∀ p : ZMod L × ZMod L, ¬ (plaquetteOperator s p).IsSymmetric) ∧
      ¬ (H s).IsSymmetric := by
  intro H
  have h1 : L ≠ 1 := by omega
  have hφ : (√Real.goldenRatio) ^ 2 = Real.goldenRatio :=
    Real.sq_sqrt Real.goldenRatio_pos.le
  have hs4 : s ^ 4 = s ^ 2 + 1 := by
    have hI : Complex.I ^ 4 = 1 := by simp
    rw [hs, mul_pow, mul_pow, Complex.I_sq, hI, one_mul, neg_one_mul]
    norm_cast
    rw [inv_pow, inv_pow, show 4 = 2 * 2 from rfl, pow_mul, hφ]
    rw [← inv_pow, show Real.goldenRatio⁻¹ = Real.goldenRatio - 1 from
      inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)]
    linear_combination Real.goldenRatio_sq
  have hF4 : ((√Real.goldenRatio : ℝ) : ℂ) ^ 4 = ((√Real.goldenRatio : ℝ) : ℂ) ^ 2 + 1 := by
    norm_cast
    rw [show 4 = 2 * 2 from rfl, pow_mul, hφ, Real.goldenRatio_sq]
  obtain ⟨hspan, hev, hrank⟩ := spectrum_hamiltonian (L := L) ⟨s, hs4⟩ hL
  obtain ⟨-, hevF, hrankF⟩ := spectrum_hamiltonian (L := L) ⟨_, hF4⟩ hL
  have hconj : (starRingEnd ℂ) s = -s := by simp [hs, Complex.conj_ofReal]
  refine ⟨⟨isIdempotentElem_plaquetteOperator ⟨s, hs4⟩ h1,
    commute_plaquetteOperator ⟨s, hs4⟩ hL, hspan, hev, ?_, hrank, ⟨hrankF, fun μ hμ => ?_⟩,
    fun μ hμ hne => ?_⟩, not_isSymmetric_plaquetteOperator ⟨s, hs4⟩ hconj h1, ?_⟩
  · rw [Module.End.hasEigenvalue_iff]
    intro h
    rw [h, finrank_bot] at hrank
    exact absurd hrank (by norm_num)
  · obtain ⟨k, hk, rfl⟩ := hevF μ hμ
    rw [Complex.neg_re, Complex.natCast_re, neg_le_neg_iff]
    exact_mod_cast hk
  · obtain ⟨k, hk, rfl⟩ := hev μ hμ
    have hlt : k + 1 ≤ L ^ 2 := lt_of_le_of_ne hk fun h => hne (by rw [h, Nat.cast_pow])
    have hlt' : (k : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by exact_mod_cast hlt
    rw [Complex.neg_re, Complex.natCast_re]
    linarith
  · rw [show H s = -∑ f, plaquetteOperator s f from hamiltonian_one_sub s]
    exact not_isSymmetric_neg_sum_plaquetteOperator ⟨s, hs4⟩ hconj h1

end YangLee

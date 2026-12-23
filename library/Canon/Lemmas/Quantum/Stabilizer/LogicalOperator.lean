/-
Nontrivial logical operators by their action on the code space.
-/
import Canon.Lemmas.Quantum.Stabilizer.CodeDimension
import Canon.Lemmas.Quantum.Stabilizer.Correctable

/-!
# Nontrivial logical operators act on the code space

A Pauli operator is a nontrivial logical operator of a stabilizer code exactly when it preserves
the code space and does not act there as a scalar.  These are the errors that the code cannot
detect.

## Main results

* `Quantum.IsStabilizerGroup.isNontrivialLogical_iff`: nontrivial logical operators by their action.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
  {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}

/-- A stabilizer code has a nonzero code vector. -/
theorem IsStabilizerGroup.codeSpace_ne_bot (hS : IsStabilizerGroup S) :
    stabilizerCodeSpace S ≠ ⊥ := fun h => by
  have := hS.finrank_codeSpace
  rw [h, finrank_bot, zero_mul] at this
  exact absurd this.symm (by positivity)

/-- An operator that commutes with the stabilizers preserves the code space. -/
theorem apply_mem_stabilizerCodeSpace (h : ∀ s ∈ S, Commute P s) {ψ : QubitSpace ι}
    (hψ : ψ ∈ stabilizerCodeSpace S) : P.1 ψ ∈ stabilizerCodeSpace S := by
  rw [mem_stabilizerCodeSpace_iff] at hψ ⊢
  intro s hs
  rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, ← (h s hs).eq, Submonoid.coe_mul,
    mul_apply_eq_comp, hψ s hs]

/-- **Nontrivial logical operators** are the Pauli operators that preserve the code space and do
not act on it as scalars. -/
theorem IsStabilizerGroup.isNontrivialLogical_iff (hS : IsStabilizerGroup S)
    (hP : P ∈ pauliGroup ι) : IsNontrivialLogical S P ↔
      (∀ ψ ∈ stabilizerCodeSpace S, P.1 ψ ∈ stabilizerCodeSpace S) ∧
        ¬∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S, P.1 ψ = c • ψ := by
  have hG := hS.le_pauliGroup
  refine ⟨fun h => ⟨fun ψ => apply_mem_stabilizerCodeSpace h.2.1, ?_⟩, fun ⟨h, hc⟩ =>
    ⟨hP, commute_of_mapsTo hG hS.codeSpace_ne_bot hP h, ?_⟩⟩
  · rintro ⟨c, hc⟩
    have hn := ((isNontrivialLogical_iff_pauliBits hG hP).1 h).2
    rw [← LinearMap.BilinForm.orthogonal_orthogonal SymplecticCode.pairing_nondegenerate
      SymplecticCode.pairing_isRefl (bitsSubmodule S hG)] at hn
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, not_forall] at hn
    obtain ⟨v, hv, hvP⟩ := hn
    have hQ := pauliOfBits_mem v
    have hQP : ¬Commute P (pauliOfBits v) := fun h => hvP <| by
      have := (commute_iff_pauliBits hQ hP).1 h.symm
      rwa [pauliBits_pauliOfBits] at this
    have hQS : ∀ s ∈ S, Commute (pauliOfBits v) s := fun s hs => by
      refine ((commute_iff_pauliBits (hG hs) hQ).2 ?_).symm
      rw [pauliBits_pauliOfBits]
      exact hv _ ⟨s, hs, rfl⟩
    obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.codeSpace_ne_bot
    have h1 := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => A ψ)
      (mul_eq_neg_one_smul_mul_of_not_commute hP hQ hQP)
    simp only [mul_apply_eq_comp, smul_apply, hc ψ hψ,
      hc _ (apply_mem_stabilizerCodeSpace hQS hψ), map_smul] at h1
    have h2 : (2 * c) • (pauliOfBits v).1 ψ = 0 := by linear_combination (norm := module) h1
    have hne (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : U.1 ψ ≠ 0 := fun h => h0 <|
      norm_eq_zero.1 <| by rw [← ContinuousLinearMap.norm_map_of_mem_unitary U.2 ψ, h, norm_zero]
    have h3 : c = 0 := by simpa [hne] using h2
    exact hne P (by rw [hc ψ hψ, h3, zero_smul])
  · rintro ⟨a, s, hs, h⟩
    exact hc ⟨Complex.I ^ a, fun ψ hψ => by
      rw [h, smul_apply, (mem_stabilizerCodeSpace_iff ψ).1 hψ s hs]⟩

end Quantum

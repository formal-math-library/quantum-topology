import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Coassociative
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Existence
import Canon.QuantumGroup.Woronowicz

/-!
# Slice maps and the Haar state of a coassociative comultiplication

The slice maps of a state exist, and a coassociative comultiplication with the two cancellation
properties on a nonzero algebra has exactly one Haar state. The cancellation properties are taken
with the comultiplication as the left factor.

## Main results

* `exists_slices`, `exists_invariant_of_isHaarState`, `existsUnique_isHaarState_of_coassoc`.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A]

/-- A state has both slice maps on the minimal tensor square. -/
theorem exists_slices {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ) :
    ∃ L R : CStarMinTensor A A →L[ℂ] A,
      (∀ a b, L (tmul a b) = φ b • a) ∧ ∀ a b, R (tmul a b) = φ a • b := by
  let φ' : StrongDual ℂ A :=
    φ.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hφ.norm_apply_le a
  have hφ' : IsState φ'.toLinearMap := hφ
  exact ⟨rightSlice φ', leftSlice φ', rightSlice_tmul hφ', leftSlice_tmul hφ'⟩

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A Haar state is continuous and invariant on both sides. -/
theorem exists_invariant_of_isHaarState {k : A →ₗ[ℂ] ℂ} (hk : IsHaarState Δ k) :
    ∃ h : StrongDual ℂ A, h.toLinearMap = k ∧ (∀ a, rightConv Δ h a = h a • 1) ∧
      ∀ a, leftConv Δ h a = h a • 1 := by
  obtain ⟨hs, S, R, hS, hR, hinv⟩ := hk
  let h : StrongDual ℂ A := k.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hs.norm_apply_le a
  have hh : IsState h.toLinearMap := hs
  obtain rfl : S = rightSlice h := clm_ext fun a b => (hS a b).trans (rightSlice_tmul hh a b).symm
  obtain rfl : R = leftSlice h := clm_ext fun a b => (hR a b).trans (leftSlice_tmul hh a b).symm
  exact ⟨h, rfl, fun a => (hinv a).1, fun a => (hinv a).2⟩

variable [Nontrivial A] {L : CStarMinTensor A A →L[ℂ] CStarMinTensor A (CStarMinTensor A A)}

/-- A coassociative comultiplication with the cancellation properties has exactly one Haar
state. -/
theorem existsUnique_isHaarState_of_coassoc
    (hL : ∀ a b, L (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
    (hco : ∀ a, L (Δ a) = mapRight A Δ (Δ a))
    (hl : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inl A A p.2) :
      Set (CStarMinTensor A A)))
    (hr : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A))) :
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h := by
  have hassoc := fun φ ψ χ => conv_assoc_of_coassoc hL hco (φ := φ) (ψ := ψ) (χ := χ)
  obtain ⟨h, ⟨hh, hrh, hlh⟩, huniq⟩ := existsUnique_invariant_of_conv_assoc hassoc
    (dense_span_mul_comul_of_comul_mul (inl A A) hl)
    (dense_span_mul_comul_of_comul_mul (inr A A) hr)
  refine ⟨h.toLinearMap, ⟨hh, rightSlice h, leftSlice h, rightSlice_tmul hh, leftSlice_tmul hh,
    fun a => ⟨hrh a, hlh a⟩⟩, ?_⟩
  intro k hk
  obtain ⟨k', rfl, hrk, hlk⟩ := exists_invariant_of_isHaarState hk
  exact congrArg _ (huniq k' ⟨hk.1, hrk, hlk⟩)

end StandardForms.CompactQuantumGroup

end

/-
Two modular extensions of super vector spaces of the same standard type, for fusion data with
unitary F-symbols and R-symbols, have the same class.
-/
import Canon.Lemmas.ModularExtension.Sixteen.Model
import Canon.Lemmas.ModularExtension.Sixteen.RealizationClass
import Canon.Lemmas.ModularExtension.Sixteen.StandardUnitary

/-!
# Modular extensions of `sVec` of the same standard type have the same class

* `TensorCat.Sixteen.IsStandard.mk_eq_mk`: two modular extensions of the category of super
  vector spaces of the same standard type `(N, F, R, e, p)` have the same class in `Mext`,
  when the blocks of `F` are unitary matrices and the values of `R` on the admissible triples
  have modulus one.
* `TensorCat.Sixteen.IsExtensionData.mk_eq_mk`: the same for the fusion data of a matrix
  model.
* `TensorCat.Sixteen.HasType.mk_eq_mk`: two modular extensions of the category of super vector
  spaces of the type of the same number `ξ` have the same class in `Mext`.
-/

namespace TensorCat.Sixteen

open CategoryTheory MonoidalCategory FSymbol

variable {S : Type} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → ℂ} {e : S}
  {R R' : S → S → S → ℂ} {p : S}

/-- Two modular extensions of the category of super vector spaces of the same standard type
have the same class in `Mext`, when the blocks of the F-symbols are unitary matrices and the
R-symbols of the admissible triples have modulus one. -/
theorem IsStandard.mk_eq_mk (hG : IsInverse N F G)
    (hU : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (F s t u v x y))
    (hRU : ∀ s t u, N s t u → R s t u * starRingEnd ℂ (R s t u) = 1)
    {E₁ E₂ : ModularExtension SVec.1} (h₁ : IsStandard N F R e p E₁.ι)
    (h₂ : IsStandard N F R e p E₂.ι) : Mext.mk E₁ = Mext.mk E₂ := by
  obtain ⟨Q₁, ε₁, hu₁, hg₁, hF₁, hR₁, ⟨i₁⟩⟩ := h₁
  obtain ⟨Q₂, ε₂, hu₂, hg₂, hF₂, hR₂, ⟨i₂⟩⟩ := h₂
  subst hF₁ hR₁
  exact mk_eq_mk_of_realization E₁ E₂ Q₁ Q₂ hu₁ hu₂ hg₁ hg₂ hF₂.symm hR₂.symm hG hU hRU p
    ⟨i₁.symm⟩ ⟨i₂.symm⟩

/-- Two modular extensions of the category of super vector spaces of the standard type of the
fusion data of a matrix model have the same class in `Mext`. -/
theorem IsExtensionData.mk_eq_mk (h : IsExtensionData N F G e R R' p)
    {E₁ E₂ : ModularExtension SVec.1} (h₁ : IsStandard N F R e p E₁.ι)
    (h₂ : IsStandard N F R e p E₂.ι) : Mext.mk E₁ = Mext.mk E₂ :=
  IsStandard.mk_eq_mk h.coherent.2.2.1 h.conj_F
    (fun s t u hN => by
      have h1 := h.inverse s t u
      rw [if_pos hN, h.conj_R] at h1
      exact h1) h₁ h₂

/-- Two modular extensions of the category of super vector spaces of the type of the same
number `ξ` have the same class in `Mext`. -/
theorem HasType.mk_eq_mk {ξ : ℂ} {E₁ E₂ : ModularExtension SVec.1} (h₁ : HasType ξ E₁.ι)
    (h₂ : HasType ξ E₂.ι) : Mext.mk E₁ = Mext.mk E₂ := by
  have h8 : ξ ^ 4 = -1 ∨ ξ ^ 4 = 1 → ξ ^ 8 ≠ -1 := by
    intro h4 h8
    have h48 : ξ ^ 8 = (ξ ^ 4) ^ 2 := by ring
    rcases h4 with h4 | h4 <;> rw [h48, h4] at h8 <;> norm_num at h8
  have h4 : ξ ^ 4 = -1 → ξ ^ 4 ≠ 1 := by
    intro h4 h4'
    rw [h4] at h4'
    norm_num at h4'
  rcases h₁ with ⟨hξ, h₁⟩ | ⟨hξ, h₁⟩ | ⟨hξ, h₁⟩ <;>
    rcases h₂ with ⟨hξ', h₂⟩ | ⟨hξ', h₂⟩ | ⟨hξ', h₂⟩
  · exact IsStandard.mk_eq_mk (isingF_isInverse hξ) (isingFInv_eq_conj hξ)
      (fun _ _ _ hN => isingR_mul_conj hξ hN) h₁ h₂
  · exact absurd hξ (h8 (Or.inl hξ'))
  · exact absurd hξ (h8 (Or.inr hξ'))
  · exact absurd hξ' (h8 (Or.inl hξ))
  · exact IsStandard.mk_eq_mk cyclicF_isInverse cyclicFInv_eq_conj
      (fun _ _ _ hN => cyclicR_mul_conj hξ hN) h₁ h₂
  · exact absurd hξ' (h4 hξ)
  · exact absurd hξ' (h8 (Or.inr hξ))
  · exact absurd hξ (h4 hξ')
  · exact IsStandard.mk_eq_mk (kleinF_isInverse hξ) (kleinFInv_eq_conj hξ)
      (fun _ _ _ hN => kleinR_mul_conj hξ hN) h₁ h₂

end TensorCat.Sixteen

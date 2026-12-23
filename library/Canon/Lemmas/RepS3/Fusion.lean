import Canon.Lemmas.RepS3.Basic

namespace CategoryTheory.RepS3

open MonoidalCategory Module

/-- The characters of `S₃` are real: `χᵢ(σ⁻¹) = χᵢ(σ)`. -/
theorem charTable_inv : ∀ (i : Fin 3) (σ : S3), charTable i σ⁻¹ = charTable i σ := by decide

/-- Orthogonality of the integer character table. -/
theorem charTable_orth : ∀ i j : Fin 3,
    ∑ σ : S3, charTable j σ * charTable i σ = if i = j then 6 else 0 := by decide

/-- `|S₃|` is invertible in `ℂ`. -/
@[instance_reducible]
noncomputable def invertibleNatCard : Invertible (Nat.card S3 : ℂ) :=
  invertibleOfNonzero (by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; norm_num)

attribute [local instance] invertibleNatCard

/-- `|S₃| = 6`. -/
theorem natCard_S3 : (Nat.card S3 : ℂ) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]; norm_num [Nat.factorial]

/-- `dim Hom(Xᵢ, W) = (1/6) Σ_σ χ_W(σ) χᵢ(σ)`. -/
theorem finrank_hom_eq (W : RepS3) (i : Fin 3) :
    (finrank ℂ (simples i ⟶ W) : ℂ) = 6⁻¹ * ∑ σ : S3, W.character σ * (charTable i σ : ℂ) := by
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant, natCard_S3]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [character_simples, charTable_inv]

/-- Schur orthogonality: `dim Hom(Xᵢ, Xⱼ) = δᵢⱼ`. -/
theorem finrank_hom_simples (i j : Fin 3) :
    finrank ℂ (simples i ⟶ simples j) = if i = j then 1 else 0 := by
  have h := finrank_hom_eq (simples j) i
  simp_rw [character_simples] at h
  have h' : (∑ σ : S3, (charTable j σ : ℂ) * (charTable i σ : ℂ)) =
      ((if i = j then 6 else 0 : ℤ) : ℂ) := by
    rw [← charTable_orth]; push_cast; rfl
  rw [h'] at h
  apply Nat.cast_injective (R := ℂ)
  rw [h]
  split_ifs <;> norm_num

/-- The fusion rules: `dim Hom(Xₗ, Xᵢ ⊗ Xⱼ) = N_{ij}^l`. -/
theorem finrank_hom_tensor (i j l : Fin 3) :
    finrank ℂ (simples l ⟶ simples i ⊗ simples j) = fusion i j l := by
  have h := finrank_hom_eq (simples i ⊗ simples j) l
  simp_rw [FDRep.char_tensor, Pi.mul_apply, character_simples] at h
  have h' : (∑ σ : S3, (charTable i σ : ℂ) * (charTable j σ : ℂ) * (charTable l σ : ℂ)) =
      ((6 * (fusion i j l : ℤ) : ℤ) : ℂ) := by
    rw [fusion_eq_char]; push_cast; rfl
  rw [h'] at h
  apply Nat.cast_injective (R := ℂ)
  rw [h]
  push_cast
  ring

/-- `|S₃| ≠ 0` in `ℂ`. -/
instance neZeroNatCard : NeZero (Nat.card S3 : ℂ) := ⟨by rw [natCard_S3]; norm_num⟩

/-- `𝟙, sgn, std` are simple. -/
theorem simple_simples (i : Fin 3) : Simple (simples i) :=
  (FDRep.simple_iff_end_is_rank_one _).2 (by simp [finrank_hom_simples])

end CategoryTheory.RepS3

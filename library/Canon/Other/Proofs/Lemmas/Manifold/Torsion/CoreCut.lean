import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SubcomplexTorsion

/-!
# Cutting a based complex along a closed set of basis vectors

A set of basis vectors that no boundary of the others enters splits a based complex into a
subcomplex and a quotient.

## Main results

* `Canon.BasedChainComplex.exists_split`
-/

noncomputable section

open Matrix Finset

namespace Canon

namespace BasedChainComplex

variable {R : Type*} [CommRing R] (C : BasedChainComplex R)

/-- A set `S` of basis vectors into which no boundary of the others enters is the basis of a
quotient by the subcomplex on the others. -/
theorem exists_split (S : ∀ i, Finset (Fin (C.rank i)))
    (hS : ∀ i, ∀ k ∈ S i, ∀ j, j ∉ S (i + 1) → C.differential i k j = 0) :
    ∃ (A Q : BasedChainComplex R) (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
      (Y : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) R),
      A.length = C.length ∧ Q.length = C.length ∧ (∀ i k, (π i k).isRight ↔ k ∈ S i) ∧
        ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
          fromBlocks (A.differential i) (Y i) 0 (Q.differential i) := by
  classical
  let π : ∀ i, Fin (C.rank i) ≃ Fin (S i)ᶜ.card ⊕ Fin (S i).card := fun i => subsetSplit (S i)
  let N : ∀ i, Matrix (Fin (S i)ᶜ.card ⊕ Fin (S i).card)
      (Fin (S (i + 1))ᶜ.card ⊕ Fin (S (i + 1)).card) R := fun i =>
    (C.differential i).submatrix (π i).symm (π (i + 1)).symm
  have hN : ∀ i, N i = fromBlocks (N i).toBlocks₁₁ (N i).toBlocks₁₂ 0 (N i).toBlocks₂₂ := by
    intro i
    conv_lhs => rw [← fromBlocks_toBlocks (N i)]
    congr 1
    ext k j
    refine hS i _ (by simp [π, subsetSplit_symm_inr, orderEmbOfFin_mem]) _ ?_
    rw [subsetSplit_symm_inl]
    exact mem_compl.1 (orderEmbOfFin_mem _ _ j)
  have hmul : ∀ i, N i * N (i + 1) = 0 := fun i => by
    simp only [N, submatrix_mul_equiv, C.differential_mul, submatrix_zero, Pi.zero_apply]
  have hblocks : ∀ i, (N i).toBlocks₁₁ * (N (i + 1)).toBlocks₁₁ = 0 ∧
      (N i).toBlocks₂₂ * (N (i + 1)).toBlocks₂₂ = 0 := fun i => by
    have h := hmul i
    rw [hN i, hN (i + 1), fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at h
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h
    exact ⟨h.1, h.2.2.2⟩
  have hzero : ∀ i, C.length < i → ∀ T : Finset (Fin (C.rank i)), T.card = 0 := fun i hi T =>
    Nat.le_zero.1 ((T.card_le_univ.trans_eq (Fintype.card_fin _)).trans_eq (C.rank_eq_zero i hi))
  refine ⟨⟨C.length, fun i => (S i)ᶜ.card, fun i hi => hzero i hi _, fun i => (N i).toBlocks₁₁,
    fun i => (hblocks i).1⟩, ⟨C.length, fun i => (S i).card, fun i hi => hzero i hi _,
    fun i => (N i).toBlocks₂₂, fun i => (hblocks i).2⟩, π, fun i => (N i).toBlocks₁₂, rfl, rfl,
    fun i k => ?_, hN⟩
  obtain ⟨j | j, rfl⟩ := (π i).symm.surjective k
  · rw [Equiv.apply_symm_apply, subsetSplit_symm_inl]
    exact iff_of_false (by simp) (mem_compl.1 (orderEmbOfFin_mem _ _ j))
  · rw [Equiv.apply_symm_apply, subsetSplit_symm_inr]
    exact iff_of_true (by simp) (orderEmbOfFin_mem _ _ j)

end BasedChainComplex

end Canon

end

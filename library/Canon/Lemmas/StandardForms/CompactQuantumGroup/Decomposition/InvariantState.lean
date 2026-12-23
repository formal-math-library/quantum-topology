import Canon.Lemmas.QuantumGroup.Corep.Averaging
import Canon.Lemmas.QuantumGroup.Corep.InvariantSubspace
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Invariant
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Coassociativity
import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Irreducible subspaces from an invariant state

Averaging with a left invariant state makes a unitary corepresentation an orthogonal sum of finite
dimensional irreducible ones.  A compact quantum group has such a state, and so has a compact
matrix quantum group.

## Main results

* `exists_invariant_state`, `exists_irreducible_subspaces`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor QuantumHaar QuantumCorep
open CompactMatrixQuantumGroup CStarAlgebra
open scoped InnerProductSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A nonzero compact quantum group, or compact matrix quantum group, has a left invariant
state. -/
theorem exists_invariant_state [Nontrivial A] (hΔ : IsCompactQuantumGroup Δ ∨
    ∃ (n : ℕ) (u : Matrix (Fin n) (Fin n) A), IsCompactMatrixQuantumGroup Δ u) :
    ∃ h : StrongDual ℂ A, IsState h.toLinearMap ∧ ∀ a, leftConv Δ h a = h a • 1 := by
  rcases hΔ with hΔ | ⟨n, u, hu⟩
  · obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
    have hassoc := fun φ ψ χ => conv_assoc_of_coassoc
      (L := ⟨{ toFun := Γ, map_add' := map_add _, map_smul' := map_smul _ }, map_continuous Γ⟩)
      hΓ hco (φ := φ) (ψ := ψ) (χ := χ)
    obtain ⟨h, ⟨hh, -, hl⟩, -⟩ := existsUnique_invariant_of_conv_assoc hassoc
      (dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left)
      (dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right)
    exact ⟨h, hh, hl⟩
  · have hbar : IsUnit (u.map star) := by
      have h := hu.isUnit_transpose.star
      rwa [show star u.transpose = u.map star from Matrix.ext fun _ _ => rfl] at h
    obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan hu.comul_apply hu.dense_adjoin)
      (dense_span_inl_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
      (dense_span_inr_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
    exact ⟨h, hh, hl⟩

/-- A unitary corepresentation is an orthogonal sum of finite-dimensional irreducible ones, each
given by a matrix in an orthonormal basis, as soon as there is a left invariant state; over the
zero algebra the state is not needed. -/
theorem exists_irreducible_subspaces
    (hA : Subsingleton A ∨ ∃ h : StrongDual ℂ A,
      IsState h.toLinearMap ∧ ∀ a, leftConv Δ h a = h a • 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : 𝓜(ℂ, compactTensor H A)} (hv : IsUnitaryCorepresentation Δ v) :
    ∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℂ (K i)) (w : Matrix (Fin m) (Fin m) A),
          (∀ k l, IsMatrixCoefficient v (b k : H) (b l : H) (w k l)) ∧
          IsUnitaryCorepMatrix Δ w ∧ IsIrreducibleMatrix w := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨PEmpty, PEmpty.elim, fun i => i.elim, Subsingleton.elim _ _, fun i => i.elim⟩
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  set c := coeff e v
  have hT : ∀ ξ : H, ξ ≠ 0 → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      Intertwines c T ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0 := by
    intro ξ hξ
    rcases hA with hA | ⟨h, hh, hl⟩
    · exact ⟨rankOne ℂ ξ ξ, star_rankOne H ξ ξ, isCompactOperator_rankOne ξ ξ,
        fun p q => Subsingleton.elim _ _, by simp [inner_smul_right, hξ]⟩
    obtain ⟨T, hsa, hc, hi, hne⟩ := exists_compact_intertwiner he hh hl hv hξ
    exact ⟨T, hsa, hc, fun p q => by rw [hi, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq],
      hne⟩
  obtain ⟨S, hmin, hpw, hdense⟩ := exists_orthogonal_family hT
  refine ⟨S, fun K => K, fun K K' hne => hpw K.2 K'.2 fun h => hne (Subtype.ext h), ?_,
    fun ⟨K, hK⟩ => ⟨(hmin K hK).1, ?_⟩⟩
  · rwa [← sSup_eq_iSup']
  have hfin : FiniteDimensional ℂ K := (hmin K hK).2.1
  have hinv := (hmin K hK).2.2.1
  let b := stdOrthonormalBasis ℂ K
  have hb : Orthonormal ℂ fun k => (b k : H) := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hcol : ∀ x, (∀ k, ⟪(b k : H), x⟫_ℂ = 0) → ∀ k, c x (b k : H) = 0 := fun x hx k =>
    (hinv _ (b k).2 x (mem_orthogonal_of_inner_eq_zero b hx)).2
  have hrow : ∀ x, (∀ k, ⟪(b k : H), x⟫_ℂ = 0) → ∀ k, c (b k : H) x = 0 := fun x hx k =>
    (hinv _ (b k).2 x (mem_orthogonal_of_inner_eq_zero b hx)).1
  have hw := coeffMatrix_mem_unitary he hb hcol hrow hv.1
  refine ⟨hfin, isIntertwiner_self_of_coeff he hinv.intertwines_starProjection, _, b,
    Matrix.of fun k l => c (b k : H) (b l : H),
    fun k l => isMatrixCoefficient_coeff he _ _,
    ⟨hw, fun i j => comul_coeff he hb hcol hv i j⟩, ?_, fun T hT' => ?_⟩
  · exact Nat.pos_of_ne_zero fun h0 => (hmin K hK).1 (Submodule.finrank_eq_zero.1 h0)
  · exact exists_eq_smul_one_of_commute b (hmin K hK) hw hT'

end StandardForms.CompactQuantumGroup

end

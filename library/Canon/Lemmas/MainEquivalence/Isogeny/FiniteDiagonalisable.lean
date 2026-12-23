import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram
import Canon.Lemmas.AffineGroup.Smooth
import Canon.MainEquivalence.IsogenyHom

/-!
# Finite diagonalisable groups

A finite diagonalisable group in characteristic zero is unramified and has a normalised integral.
The sum of its characters and their inverses is faithful.

## Main results

* `SatakeTheory.MainEquivalence.exists_isNormalizedIntegral_addMonoidAlgebra`: the integral.
* `SatakeTheory.MainEquivalence.formallyUnramified_addMonoidAlgebra`: the group is unramified.
* `SatakeTheory.MainEquivalence.exists_diagonal_comatrix`: a faithful sum of characters.
-/

noncomputable section

universe u

open HopfAlgebra RightComodule TensorProduct

namespace SatakeTheory.MainEquivalence

variable (k : Type u) [Field k] (A : Type u) [AddCommGroup A] [Finite A]

/-- The coefficient at zero is the normalised integral of a diagonalisable group. -/
theorem exists_isNormalizedIntegral_addMonoidAlgebra {k A : Type u} [Field k] [AddCommGroup A] :
    ∃ μ : AddMonoidAlgebra k A →ₗ[k] k, IsNormalizedIntegral μ := by
  classical
  let δ : AddMonoidAlgebra k A →ₗ[k] k :=
    Finsupp.lapply (0 : A) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hδ (a : A) (r : k) : δ (.single a r) = if a = 0 then r else 0 := by
    simp [δ, Finsupp.single_apply]
  refine ⟨δ, by rw [AddMonoidAlgebra.one_def, hδ, if_pos rfl], fun h ↦ ?_⟩
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | single a r =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp [AddMonoidAlgebra.comul_single, hδ, AddMonoidAlgebra.one_def]
    · simp [AddMonoidAlgebra.comul_single, hδ, ha]

/-- A finite diagonalisable group in characteristic zero is unramified. -/
theorem formallyUnramified_addMonoidAlgebra [CharZero k] :
    Algebra.FormallyUnramified k (AddMonoidAlgebra k A) := by
  refine ⟨(Submodule.subsingleton_iff (AddMonoidAlgebra k A)).1 (subsingleton_of_bot_eq_top ?_)⟩
  rw [← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨x, rfl⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single a r =>
    let D := KaehlerDifferential.D k (AddMonoidAlgebra k A)
    let x : AddMonoidAlgebra k A := .single a 1
    have hx : x ^ Nat.card A = 1 := by
      rw [AddMonoidAlgebra.single_pow, card_nsmul_eq_zero', one_pow, AddMonoidAlgebra.one_def]
    have h := D.leibniz_pow x (Nat.card A)
    have h₁ : x • D (x ^ Nat.card A) = (Nat.card A : k) • D x := by
      rw [h, smul_comm, smul_smul, mul_pow_sub_one Nat.card_pos.ne', hx, one_smul,
        Nat.cast_smul_eq_nsmul]
    rw [hx, D.map_one_eq_zero, smul_zero, eq_comm, smul_eq_zero] at h₁
    have h₂ : D (.single a r) = r • D x := by
      rw [← D.map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    exact h₂.trans (by rw [h₁.resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne'), smul_zero])

/-- A finite diagonalisable group has a faithful representation that is a sum of characters. -/
theorem exists_diagonal_comatrix : ∃ (n : ℕ) (c : Fin n → Fin n → AddMonoidAlgebra k A)
    (σ : Equiv.Perm (Fin n)) (N : ℕ), FDComod.IsComatrix (k := k) c ∧ IsSelfPairing c σ ∧
      (Matrix.of c).det = 1 ∧
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤ ∧
      (∀ i j, i ≠ j → c i j = 0) ∧ ∀ i, c i i ^ (N + 1) = 1 := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin (A ⊕ A)
  let χ (i : Fin (Fintype.card (A ⊕ A))) : A := Sum.elim id Neg.neg (e.symm i)
  let σ := (e.symm.trans (Equiv.sumComm A A)).trans e
  have hσ (i) : χ (σ i) = -χ i := by
    rcases h : e.symm i with a | a <;> simp [χ, σ, h]
  have hχ : ∑ i, χ i = 0 := by
    rw [Equiv.sum_comp e.symm (Sum.elim id Neg.neg), Fintype.sum_sum_type]
    exact (congrArg (_ + ·) (Finset.sum_neg_distrib fun a : A ↦ a)).trans (add_neg_cancel _)
  refine ⟨_, Matrix.diagonal fun i ↦ AddMonoidAlgebra.single (χ i) 1, σ, Nat.card A - 1,
    ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_, ?_, ?_, fun i j ↦ Matrix.diagonal_apply_ne _,
    fun i ↦ ?_⟩
  · rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [Matrix.diagonal_apply_ne _ hl.symm, zero_tmul])
      (by simp), Matrix.diagonal_apply_eq]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, AddMonoidAlgebra.comul_single]
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero, tmul_zero]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero, if_neg hij]
  · rw [Finset.sum_eq_single i (fun l _ hl ↦ by rw [Matrix.diagonal_apply_ne _ hl.symm, zero_mul])
      (by simp), Matrix.diagonal_apply_eq]
    rcases eq_or_ne j (σ i) with rfl | hij
    · rw [Matrix.diagonal_apply_eq, if_pos rfl, AddMonoidAlgebra.single_mul_single, hσ,
        add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    · rw [Matrix.diagonal_apply_ne _ hij, if_neg hij, mul_zero]
  · have h := map_prod (AddMonoidAlgebra.of k A) (fun i ↦ Multiplicative.ofAdd (χ i)) Finset.univ
    rw [← ofAdd_sum, hχ, ofAdd_zero, map_one] at h
    exact (Matrix.det_diagonal).trans h.symm
  · rw [eq_top_iff]
    rintro x -
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single a r =>
      rw [← mul_one r, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single]
      refine Subalgebra.smul_mem _ ?_ r
      exact Algebra.subset_adjoin ⟨(e (.inl a), e (.inl a)), by simp [χ]⟩
  · rw [Nat.sub_add_cancel Nat.card_pos, Matrix.diagonal_apply_eq, AddMonoidAlgebra.single_pow,
      card_nsmul_eq_zero', one_pow, AddMonoidAlgebra.one_def]

end SatakeTheory.MainEquivalence

end

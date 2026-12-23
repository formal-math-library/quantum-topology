/-
The quantum group of type A as a triangular algebra on a chain.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.Injectivity
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwo
import Canon.QuantumGroup.RootLattice

/-!
# The triangular presentation of `U_q` of type A

The generators `E i` of the chain and the generators `F i` of the reversed chain, both extended by
zero to all natural numbers, with the group-like elements `K μ`, form a triangular presentation
in the sense of `QuantumGroup.TypeAStraightening.IsTriangular`.
-/

namespace QuantumGroup.TypeAStraightening

/-- A family on a finite chain, extended by zero. -/
def extendZero {A : Type*} [Zero A] {n : ℕ} (x : Fin n → A) (l : ℕ) : A :=
  if h : l < n then x ⟨l, h⟩ else 0

/-- The extension agrees with the family on the chain. -/
theorem extendZero_apply {A : Type*} [Zero A] {n : ℕ} (x : Fin n → A) (i : Fin n) :
    extendZero x i = x i := by
  rw [extendZero, dif_pos i.isLt]

/-- The extension vanishes beyond the chain. -/
theorem extendZero_of_le {A : Type*} [Zero A] {n : ℕ} (x : Fin n → A) {l : ℕ} (hl : n ≤ l) :
    extendZero x l = 0 := by
  rw [extendZero, dif_neg (by omega)]

/-- The Serre relations on a finite chain give those of the extension by zero. -/
theorem isChainSerre_extendZero {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {q : k}
    {n : ℕ} (x : Fin n → A) (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → Commute (x i) (x j))
    (hserre : ∀ i j : Fin n, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      x i * x i * x j + x j * x i * x i = (q + q⁻¹) • (x i * x j * x i)) :
    IsChainSerre q (extendZero x) := by
  have hval : ∀ l (h : l < n), extendZero x l = x ⟨l, h⟩ := fun l h => dif_pos h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases hj : j < n
    · rw [hval j hj, hval i (by omega)]
      exact hcomm _ _ hij
    · rw [extendZero_of_le x (show n ≤ j by omega)]
      exact Commute.zero_right _
  · by_cases hj : i + 1 < n
    · rw [hval _ hj, hval i (by omega)]
      exact hserre _ _ (Or.inl rfl)
    · rw [extendZero_of_le x (by omega : n ≤ i + 1)]
      simp
  · by_cases hj : i + 1 < n
    · rw [hval _ hj, hval i (by omega)]
      exact hserre _ _ (Or.inr rfl)
    · rw [extendZero_of_le x (by omega : n ≤ i + 1)]
      simp

/-- The Serre exponent of neighbours in type A is two. -/
theorem serreExp_typeA_adjacent {n : ℕ} {i j : Fin n}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : (CartanDatum.typeA n).serreExp i j = 2 := by
  have : CartanMatrix.A n i j = -1 := by
    rw [CartanMatrix.A, Matrix.of_apply, if_neg (by rintro rfl; omega)]
    exact if_pos h
  simp [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, this]

/-- The Serre exponent of distant nodes in type A is one. -/
theorem serreExp_typeA_far {n : ℕ} {i j : Fin n} (h : (i : ℕ) + 1 < j) :
    (CartanDatum.typeA n).serreExp i j = 1 := by
  have : CartanMatrix.A n i j = 0 := by
    rw [CartanMatrix.A, Matrix.of_apply, if_neg (by rintro rfl; omega), if_neg (by omega)]
  simp [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, this]

/-- The symmetrisers of type A are one. -/
theorem d_typeA {n : ℕ} (i : Fin n) : (CartanDatum.typeA n).d i = 1 :=
  rfl

/-- The quantum group of type A over a field, with a parameter `q` such that `q + q⁻¹ ≠ 0`, is
triangular on the chain, the `F`s read along the reversed chain. -/
theorem isTriangular_uq {k : Type*} [Field k] (q : kˣ) (hq2 : (q : k) + (q : k)⁻¹ ≠ 0) (n : ℕ) :
    IsTriangular (q : k) (q : k)
      (extendZero fun i => Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA n)) i)
      (extendZero fun i => Uq.F k q (RootDatum.rootLattice (CartanDatum.typeA n)) i.rev)
      (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n))) n := by
  set R := RootDatum.rootLattice (CartanDatum.typeA n)
  have hs : ∀ {A : Type _} [Ring A] [Algebra k A] (x y : A) {i j : Fin n},
      ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      qSerre k (q ^ (CartanDatum.typeA n).d i) ((CartanDatum.typeA n).serreExp i j) x y = 0 →
      x * x * y + y * x * x = ((q : k) + (q : k)⁻¹) • (x * y * x) := by
    intro A _ _ x y i j h h0
    rw [d_typeA, pow_one, serreExp_typeA_adjacent h, qSerre_exp_two, sq, Units.val_inv_eq_inv_val,
      sub_add_eq_add_sub, sub_eq_zero, ← mul_assoc y] at h0
    exact h0
  have hc : ∀ {A : Type _} [Ring A] [Algebra k A] (x y : A) {i j : Fin n},
      (i : ℕ) + 1 < j →
      qSerre k (q ^ (CartanDatum.typeA n).d i) ((CartanDatum.typeA n).serreExp i j) x y = 0 →
      Commute x y := by
    intro A _ _ x y i j h h0
    rw [serreExp_typeA_far h] at h0
    simpa [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, Commute,
      SemiconjBy, ← sub_eq_add_neg, sub_eq_zero] using h0
  have hrev : ∀ {i j : Fin n}, (i : ℕ) + 1 < j → ((j.rev : Fin n) : ℕ) + 1 < i.rev := fun h => by
    simp only [Fin.val_rev]
    omega
  refine
    { q_ne := q.ne_zero
      q_two := hq2
      q'_ne := q.ne_zero
      q'_two := hq2
      serreE := isChainSerre_extendZero _
        (fun i j h => hc _ _ h (Uq.qSerre_E (by rintro rfl; omega)))
        (fun i j h => hs _ _ h (Uq.qSerre_E (by rintro rfl; omega)))
      serreF := isChainSerre_extendZero _
        (fun i j h => (hc _ _ (hrev h) (Uq.qSerre_F (fun e => by
          rw [Fin.rev_inj] at e
          subst e
          omega))).symm)
        (fun i j h => hs _ _ (by simp only [Fin.val_rev]; omega)
          (Uq.qSerre_F (fun e => by
            rw [Fin.rev_inj] at e
            subst e
            omega)))
      E_eq_zero := fun l hl => extendZero_of_le _ hl
      F_eq_zero := fun l hl => extendZero_of_le _ hl
      K_zero := Uq.K_zero
      K_add := fun a b => (Uq.K_mul_K a b).symm
      K_E := ?_
      K_F := ?_
      comm_EF := ?_
      generate := ?_ }
  · intro l a
    by_cases hl : l < n
    · rw [extendZero, dif_pos hl]
      exact ⟨_, Uq.K_mul_E a _⟩
    · exact ⟨1, by simp [extendZero_of_le _ (not_lt.1 hl)]⟩
  · intro l a
    by_cases hl : l < n
    · rw [extendZero, dif_pos hl]
      refine ⟨((q ^ (-R.pairing (Fin.rev ⟨l, hl⟩) a) : kˣ) : k)⁻¹, ?_⟩
      rw [Uq.K_mul_F a, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    · exact ⟨1, by simp [extendZero_of_le _ (not_lt.1 hl)]⟩
  · intro i j
    by_cases hi : i < n
    · by_cases hj : j < n
      · rw [extendZero, dif_pos hi, extendZero, dif_pos hj]
        rcases eq_or_ne (⟨j, hj⟩ : Fin n) (Fin.rev ⟨i, hi⟩) with e | e
        · rw [e, ← neg_sub, Uq.E_mul_F_sub]
          refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_))
          · exact Submodule.subset_span ⟨_, rfl⟩
          · exact Submodule.subset_span ⟨_, rfl⟩
        · rw [Uq.E_mul_F_comm e, sub_self]
          exact Submodule.zero_mem _
      · simp [extendZero_of_le _ (not_lt.1 hj)]
    · simp [extendZero_of_le _ (not_lt.1 hi)]
  · refine Algebra.eq_top_iff.2 fun x => ?_
    induction x using Uq.induction_on with
    | E i => exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, extendZero_apply _ i⟩))
    | F i =>
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i.rev, by
        rw [extendZero_apply, Fin.rev_rev]⟩))
    | K μ => exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb

end QuantumGroup.TypeAStraightening

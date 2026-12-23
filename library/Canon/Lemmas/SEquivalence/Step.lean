/-
One step between two lattices, and the removal of a singular part.
-/
import Canon.Lemmas.SEquivalence.Closed
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# An enlargement that reduces in two ways

Let `p` be an integer and `A` a matrix whose first column is divisible by `p`, and by `p * p` in
the first entry, with `A - Aᵀ` pairing the first vector with the second alone.  One matrix of two
more rows and columns has a zero row and a zero column; removing the first gives `A`, removing
the second gives `A` written in the lattice with the first vector divided and the second
multiplied by `-p`.

* `Matrix.IsSEquivClosed.step`: the two matrices are related.
* `Matrix.IsSEquivClosed.exists_det_ne_zero`: every admissible matrix is related to one with a
  determinant that is not zero.
-/

namespace Matrix

open Sum

variable {ι κ : Type}

/-- The matrix in the lattice with the first vector divided and the second multiplied by `-p`. -/
def stepTarget (A : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ) (p a α : ℤ) (β : κ → ℤ) :
    Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ :=
  fromBlocks !![a, -(p * α + 1); -(p * α), p * p * A (inl 1) (inl 1)]
    (of fun i r => ![β r, -p * A (inl 1) (inr r)] i)
    (of fun r j => ![β r, -p * A (inr r) (inl 1)] j) A.toBlocks₂₂

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
set_option maxHeartbeats 2000000 in
-- the products of block matrices are expanded entry by entry
/-- **The step.** -/
theorem step [Fintype κ] [DecidableEq κ] (A : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ) (p a α : ℤ)
    (β : κ → ℤ) (h00 : A (inl 0) (inl 0) = p * p * a) (h10 : A (inl 1) (inl 0) = p * α)
    (h01 : A (inl 0) (inl 1) = p * α + 1) (hr0 : ∀ r, A (inr r) (inl 0) = p * β r)
    (h0r : ∀ r, A (inl 0) (inr r) = p * β r) : R A (stepTarget A p a α β) := by
  let core : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ :=
    fromBlocks !![a, α; α, A (inl 1) (inl 1)] (of fun i r => ![β r, A (inl 1) (inr r)] i)
      (of fun r j => ![β r, A (inr r) (inl 1)] j) A.toBlocks₂₂
  let P : Matrix ((Fin 2 ⊕ κ) ⊕ Fin 2) ((Fin 2 ⊕ κ) ⊕ Fin 2) ℤ :=
    fromBlocks core (of fun i j => ![-(Pi.single (inl 0) 1 : Fin 2 ⊕ κ → ℤ) i, 0] j)
      (of fun r j => ![0, (Pi.single (inl 1) 1 : Fin 2 ⊕ κ → ℤ) j] r) !![0, 0; p, 0]
  let T : Matrix ((Fin 2 ⊕ κ) ⊕ Fin 2) ((Fin 2 ⊕ κ) ⊕ Fin 2) ℤ :=
    fromBlocks (fromBlocks !![p, 0; 0, 1] 0 0 1)
      (of fun i j => ![-(Pi.single (inl 0) 1 : Fin 2 ⊕ κ → ℤ) i, 0] j)
      (of fun r j => ![0, (Pi.single (inl 0) 1 : Fin 2 ⊕ κ → ℤ) j] r) !![0, 1; 0, 0]
  let T' : Matrix ((Fin 2 ⊕ κ) ⊕ Fin 2) ((Fin 2 ⊕ κ) ⊕ Fin 2) ℤ :=
    fromBlocks (fromBlocks !![0, 0; 0, 1] 0 0 1)
      (of fun i j => ![0, (Pi.single (inl 0) 1 : Fin 2 ⊕ κ → ℤ) i] j)
      (of fun r j => ![-(Pi.single (inl 0) 1 : Fin 2 ⊕ κ → ℤ) j, 0] r) !![0, p; 1, 0]
  let U : Matrix ((Fin 2 ⊕ κ) ⊕ Fin 2) ((Fin 2 ⊕ κ) ⊕ Fin 2) ℤ :=
    fromBlocks (fromBlocks !![1, 0; 0, -p] 0 0 1)
      (of fun i j => ![(Pi.single (inl 1) 1 : Fin 2 ⊕ κ → ℤ) i, 0] j)
      (of fun r j => ![(Pi.single (inl 1) 1 : Fin 2 ⊕ κ → ℤ) j, 0] r) !![0, 0; 0, 1]
  let U' : Matrix ((Fin 2 ⊕ κ) ⊕ Fin 2) ((Fin 2 ⊕ κ) ⊕ Fin 2) ℤ :=
    fromBlocks (fromBlocks !![1, 0; 0, 0] 0 0 1)
      (of fun i j => ![(Pi.single (inl 1) 1 : Fin 2 ⊕ κ → ℤ) i, 0] j)
      (of fun r j => ![(Pi.single (inl 1) 1 : Fin 2 ⊕ κ → ℤ) j, 0] r) !![p, 0; 0, 1]
  have e₁ : T * T' = 1 ∧ T' * T = 1 := by
    constructor <;> ext ((i | i) | i) ((j | j) | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [T, T', mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
  have e₂ : U * U' = 1 ∧ U' * U = 1 := by
    constructor <;> ext ((i | i) | i) ((j | j) | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [U, U', mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
  have k₁ := hR.congr P T T' e₁.1 e₁.2
  have l₁ := hR.reduce_row (T.transpose * P * T)
    (by
      rintro ((j | j) | j) <;> (try fin_cases j) <;>
        simp [T, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
    (by simp [T, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
    (by
      rintro (j | j) <;> (try fin_cases j) <;>
        simp [T, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply])
  have c₁ : (T.transpose * P * T).toBlocks₁₁ = A := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [T, P, core, toBlocks₁₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        one_apply, h00, h10, h01, hr0, h0r] <;> ring
  have k₂ := hR.congr P U U' e₂.1 e₂.2
  have l₂ := hR.reduce_col (U.transpose * P * U)
    (by
      rintro ((j | j) | j) <;> (try fin_cases j) <;>
        simp [U, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply])
    (by simp [U, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
    (by
      rintro (j | j) <;> (try fin_cases j) <;>
        simp [U, P, core, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply])
  have c₂ : (U.transpose * P * U).toBlocks₁₁ = stepTarget A p a α β := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [U, P, core, stepTarget, toBlocks₁₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, one_apply] <;> ring
  rw [c₁] at l₁
  rw [c₂] at l₂
  exact hR.trans (hR.trans (hR.symm l₁) (hR.symm k₁)) (hR.trans k₂ l₂)

end IsSEquivClosed

/-- A vector that is not zero is a multiple of one with a left inverse. -/
theorem exists_primitive [Fintype ι] {w : ι → ℤ} (hw : w ≠ 0) :
    ∃ (c : ℤ) (v g : ι → ℤ), c ≠ 0 ∧ w = c • v ∧ g ⬝ᵥ v = 1 := by
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal (Ideal.span (Set.range w))
  have hv : ∀ i, ∃ v, w i = c * v := fun i => by
    have h : w i ∈ Submodule.span ℤ {c} := hc ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨v, by rw [← hv, smul_eq_mul, mul_comm]⟩
  choose v hv using hv
  have hc₀ : c ≠ 0 := fun h => hw <| funext fun i => by simp [hv i, h]
  have hmem : c ∈ Ideal.span (Set.range w) := by
    rw [hc]
    exact Submodule.mem_span_singleton_self c
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨c, v, g, hc₀, funext fun i => hv i, mul_left_cancel₀ hc₀ ?_⟩
  rw [mul_one, dotProduct, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
  rw [hv i]
  ring

/-- The entries of a congruent matrix are the values of the form on the columns. -/
theorem transpose_mul_mul_apply [Fintype ι] (P : Matrix ι κ ℤ) (V : Matrix ι ι ℤ) (i j : κ) :
    (P.transpose * V * P) i j = (fun a => P a i) ⬝ᵥ (V *ᵥ fun a => P a j) := by
  rw [Matrix.mul_assoc]
  rfl

/-- In an adapted basis the first row differs from the first column by the second unit vector. -/
theorem congr_adapted [Fintype ι] [DecidableEq κ] (V : Matrix ι ι ℤ)
    (P : Matrix ι (Fin 2 ⊕ κ) ℤ) (v : ι → ℤ) (hv : ∀ i, P i (inl 0) = v i)
    (hS : ∀ j, v ⬝ᵥ ((V - V.transpose) *ᵥ fun i => P i j) = if j = inl 1 then 1 else 0)
    (j : Fin 2 ⊕ κ) : (P.transpose * V * P) (inl 0) j =
      (P.transpose * V * P) j (inl 0) + if j = inl 1 then 1 else 0 := by
  rw [transpose_mul_mul_apply, transpose_mul_mul_apply, ← hS j, funext hv, sub_mulVec,
    dotProduct_sub, mulVec_transpose, dotProduct_comm v (_ ᵥ* V), dotProduct_mulVec _ V v]
  ring

/-- A congruence carries an inverse of the skew form to one. -/
theorem congr_skew_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V Si : Matrix ι ι ℤ} (hSi : (V - V.transpose) * Si = 1) (P : Matrix ι κ ℤ)
    (Q : Matrix κ ι ℤ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P.transpose * V * P - (P.transpose * V * P).transpose) * (Q * Si * Q.transpose) = 1 := by
  rw [show P.transpose * V * P - (P.transpose * V * P).transpose =
      P.transpose * (V - V.transpose) * P by
    simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P, hPQ, Matrix.one_mul, ← Matrix.mul_assoc (V - _), hSi, Matrix.one_mul,
    ← transpose_mul, hQP, transpose_one]

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
/-- **The singular part can be removed.** -/
theorem exists_det_ne_zero {n : ℕ} (V Si : Matrix (Fin n) (Fin n) ℤ)
    (hSi : (V - V.transpose) * Si = 1) :
    ∃ (m : ℕ) (V' Si' : Matrix (Fin m) (Fin m) ℤ),
      R V V' ∧ V'.det ≠ 0 ∧ (V' - V'.transpose) * Si' = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hd : V.det = 0
    swap
    · exact ⟨n, V, Si, hR.refl V, hd, hSi⟩
    obtain ⟨w, hw, hVw⟩ := exists_mulVec_eq_zero_iff.2 hd
    obtain ⟨c, v, g, hc, rfl, hg⟩ := exists_primitive hw
    have hVv : V *ᵥ v = 0 := by
      rw [mulVec_smul] at hVw
      exact (smul_eq_zero.1 hVw).resolve_left hc
    obtain ⟨m, P, Q, hPQ, hQP, hv, hS⟩ := exists_adapted_basis V Si hSi v g hg
    set B := P.transpose * V * P with hB
    have hcol : ∀ i, B i (inl 0) = 0 := fun i => by
      rw [hB, transpose_mul_mul_apply, funext hv, hVv, dotProduct_zero]
    have hrow : ∀ j, B (inl 0) j = if j = inl 1 then 1 else 0 := fun j => by
      rw [hB, congr_adapted V P v hv hS, ← hB, hcol, zero_add]
    let e : Fin m ⊕ Fin 2 ≃ Fin 2 ⊕ Fin m :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)).trans (Equiv.sumComm _ _)
    have he : ∀ r, e (inl r) = inr r := fun r => rfl
    have he₀ : e (inr 0) = inl 1 := rfl
    have he₁ : e (inr 1) = inl 0 := rfl
    have h₁ := hR.congr V (P.submatrix id e) (Q.submatrix e id)
      (by rw [submatrix_mul_equiv, hPQ, submatrix_id_id])
      (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hQP, submatrix_one_equiv])
    have hB' : (P.submatrix id e).transpose * V * P.submatrix id e = B.submatrix e e := by
      ext i j
      simp only [hB, transpose_mul_mul_apply, submatrix_apply, id_eq]
    rw [hB'] at h₁
    have h₃ := hR.reduce_col (B.submatrix e e) (fun i => by simp [he₁, hcol])
      (by simp [he₀, he₁, hrow]) (fun i => by simp [he, he₁, hrow])
    set V₀ := (B.submatrix e e).toBlocks₁₁ with hV₀
    have hB2 : ∀ r s, V₀ r s = B (inr r) (inr s) := fun r s => rfl
    obtain ⟨M, hM⟩ : ∃ M, (B - B.transpose) * M = 1 :=
      ⟨_, congr_skew_mul hSi P Q hPQ hQP⟩
    have hM₁ : ∀ j, M (inl 1) (inr j) = 0 := fun j => by
      simpa [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hcol]
        using congrFun (congrFun hM (inl 0)) (inr j)
    have hlt : m < n := by
      have hn : n = 2 + m := by
        have e' : (Fin 2 ⊕ Fin m → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
          LinearEquiv.ofLinearMap (toLin' P) (toLin' Q) (by rw [← toLin'_mul, hPQ, toLin'_one])
            (by rw [← toLin'_mul, hQP, toLin'_one])
        simpa using e'.finrank_eq.symm
      omega
    obtain ⟨k, V', Si', hk, hk'⟩ := ih m hlt V₀ M.toBlocks₂₂ (by
      ext r s
      have h := congrFun (congrFun hM (inr r)) (inr s)
      simp only [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hM₁, mul_zero, add_zero,
        sub_apply, transpose_apply, hcol, hrow, reduceCtorEq, if_false, sub_zero, zero_mul,
        zero_add, one_apply, Sum.inr.injEq] at h
      simp only [mul_apply, sub_apply, transpose_apply, hB2, toBlocks₂₂, of_apply, one_apply, h])
    exact ⟨k, V', Si', hR.trans (hR.trans h₁ h₃) hk, hk'⟩

end IsSEquivClosed

end Matrix

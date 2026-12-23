/-
Diagonal forms of matrices over the fraction field of a valuation ring.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Diagonal forms over a valuation ring

A square matrix with entries in a field becomes diagonal after multiplication on both sides by
matrices that are invertible over a given valuation ring of the field.

## Main results

* `ShortProofs.QuiverStability.exists_units_mul_diagonal_mul`: the diagonal form.
-/

namespace ShortProofs.QuiverStability

open Matrix

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The matrices over the field of the matrices over the valuation ring. -/
abbrev ofIntegral {n : Type*} [Fintype n] [DecidableEq n] : Matrix n n O →+* Matrix n n K :=
  O.subtype.mapMatrix

/-- The matrix `M` is diagonalised by invertible matrices over `O`. -/
def HasDiagonalForm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) : Prop :=
  ∃ (P Q : (Matrix n n O)ˣ) (a : n → K),
    M = ofIntegral O (P : Matrix n n O) * diagonal a * ofIntegral O (Q : Matrix n n O)

theorem HasDiagonalForm.mul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (h : HasDiagonalForm O M) (P Q : (Matrix n n O)ˣ) :
    HasDiagonalForm O
      (ofIntegral O (P : Matrix n n O) * M * ofIntegral O (Q : Matrix n n O)) := by
  obtain ⟨P', Q', a, rfl⟩ := h
  exact ⟨P * P', Q' * Q, a, by simp only [Units.val_mul, map_mul, Matrix.mul_assoc]⟩

theorem HasDiagonalForm.of_reindex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e : n ≃ m) {M : Matrix n n K}
    (h : HasDiagonalForm O (M.submatrix e.symm e.symm)) : HasDiagonalForm O M := by
  obtain ⟨P, Q, a, h⟩ := h
  refine ⟨Units.map (reindexAlgEquiv O O e.symm).toMonoidHom P,
    Units.map (reindexAlgEquiv O O e.symm).toMonoidHom Q, a ∘ e, ?_⟩
  have hM : M = ((ofIntegral O (P : Matrix m m O) * diagonal a) *
      ofIntegral O (Q : Matrix m m O)).submatrix e e := by
    rw [← h, submatrix_submatrix]
    simp
  rw [hM, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv]
  rfl

/-- The diagonal form of a block matrix from that of its lower block. -/
theorem HasDiagonalForm.fromBlocks {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (h : HasDiagonalForm O M) (x : Unit → K) :
    HasDiagonalForm O (Matrix.fromBlocks (diagonal x) 0 0 M) := by
  obtain ⟨P, Q, a, rfl⟩ := h
  let block (U : (Matrix n n O)ˣ) : (Matrix (Unit ⊕ n) (Unit ⊕ n) O)ˣ :=
    ⟨Matrix.fromBlocks 1 0 0 (U : Matrix n n O), Matrix.fromBlocks 1 0 0 (↑U⁻¹ : Matrix n n O),
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  refine ⟨block P, block Q, Sum.elim x a, ?_⟩
  have hone : (1 : Matrix Unit Unit O).map (O.subtype) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  simp only [block, ofIntegral, RingHom.mapMatrix_apply, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), hone, ← fromBlocks_diagonal, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]

/-- A matrix whose corner has the largest valuation reduces to a block diagonal one. -/
theorem hasDiagonalForm_of_corner {n : Type*} [Fintype n] [DecidableEq n]
    (hn : ∀ M : Matrix n n K, HasDiagonalForm O M) (M : Matrix (Unit ⊕ n) (Unit ⊕ n) K)
    (h0 : M (.inl ()) (.inl ()) ≠ 0)
    (hmax : ∀ i j, O.valuation (M i j) ≤ O.valuation (M (.inl ()) (.inl ()))) :
    HasDiagonalForm O M := by
  have hO : ∀ i j, M i j / M (.inl ()) (.inl ()) ∈ O := fun i j => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax i j) zero_le
  let l : Matrix n Unit O := Matrix.of fun i _ => ⟨_, hO (.inr i) (.inl ())⟩
  let r : Matrix Unit n O := Matrix.of fun _ j => ⟨_, hO (.inl ()) (.inr j)⟩
  let L : (Matrix (Unit ⊕ n) (Unit ⊕ n) O)ˣ :=
    ⟨Matrix.fromBlocks 1 0 l 1, Matrix.fromBlocks 1 0 (-l) 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let R : (Matrix (Unit ⊕ n) (Unit ⊕ n) O)ˣ :=
    ⟨Matrix.fromBlocks 1 r 0 1, Matrix.fromBlocks 1 (-r) 0 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let D : Matrix n n K := Matrix.of fun i j => M (.inr i) (.inr j) -
    M (.inr i) (.inl ()) / M (.inl ()) (.inl ()) * M (.inl ()) (.inr j)
  convert ((hn D).fromBlocks O (fun _ => M (.inl ()) (.inl ()))).mul O L R using 1
  have hone : (1 : Matrix Unit Unit O).map (O.subtype) = 1 ∧
      (1 : Matrix n n O).map (O.subtype) = 1 :=
    ⟨Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)⟩
  simp only [L, R, ofIntegral, RingHom.mapMatrix_apply, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), hone.1, hone.2, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  ext (u | i) (v | j) <;> try cases u <;> try cases v
  · simp
  · simp [Matrix.mul_apply, r, Matrix.map_apply, mul_div_cancel₀ _ h0]
  · simp [Matrix.mul_apply, l, Matrix.map_apply, div_mul_cancel₀ _ h0]
  · simp [Matrix.mul_apply, l, r, D, Matrix.map_apply, div_mul_cancel₀ _ h0]
    field_simp
    ring

/-- The matrix of a transposition squares to the identity. -/
theorem swap_mul_swap {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n] (i j : n) :
    (1 : Matrix n n R).submatrix (Equiv.swap i j) id *
      (1 : Matrix n n R).submatrix (Equiv.swap i j) id = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Equiv.swap i j a)]
  · simp [Matrix.one_apply]
  · intro c hc
    simp [id_eq, Matrix.one_apply, Ne.symm hc]

/-- A permutation matrix, invertible over the valuation ring. -/
def swapUnit {n : Type*} [Fintype n] [DecidableEq n] (i j : n) : (Matrix n n O)ˣ :=
  ⟨(1 : Matrix n n O).submatrix (Equiv.swap i j) id, (1 : Matrix n n O).submatrix (Equiv.swap i j) id,
    swap_mul_swap i j, swap_mul_swap i j⟩

theorem ofIntegral_swapUnit_mul {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (M : Matrix n n K) :
    ofIntegral O (swapUnit O i j : Matrix n n O) * M = M.submatrix (Equiv.swap i j) id := by
  ext a b
  simp [swapUnit, Matrix.mul_apply, Matrix.one_apply, apply_ite Subtype.val]

theorem mul_ofIntegral_swapUnit {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (M : Matrix n n K) :
    M * ofIntegral O (swapUnit O i j : Matrix n n O) = M.submatrix id (Equiv.swap i j) := by
  ext a b
  simp only [swapUnit, ofIntegral, RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.submatrix_apply, id_eq]
  rw [Fintype.sum_eq_single (Equiv.swap i j b)]
  · simp [Matrix.one_apply]
  · intro c hc
    have : Equiv.swap i j c ≠ b := fun h => hc (by simp [← h])
    simp [id_eq, this]

/-- **Diagonal form over a valuation ring.** A square matrix over a field is `P D Q` with `D`
diagonal and `P`, `Q` invertible over the valuation ring. -/
theorem exists_units_mul_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    HasDiagonalForm O M := by
  refine HasDiagonalForm.of_reindex O (Fintype.equivFin n) ?_
  generalize M.submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm = N
  generalize Fintype.card n = c at N ⊢
  induction c with
  | zero => exact ⟨1, 1, 0, Subsingleton.elim _ _⟩
  | succ c ih =>
    refine HasDiagonalForm.of_reindex O
      ((finCongr (Nat.add_comm c 1)).trans (finSumFinEquiv.symm.trans
        (Equiv.sumCongr finOneEquiv (Equiv.refl _)))) ?_
    generalize N.submatrix _ _ = N'
    by_cases hN : N' = 0
    · exact ⟨1, 1, 0, by simp [hN]⟩
    obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image
      (Finset.univ (α := (Unit ⊕ Fin c) × (Unit ⊕ Fin c))) (fun p => O.valuation (N' p.1 p.2))
      Finset.univ_nonempty
    have h0 : N' i j ≠ 0 := by
      intro h
      refine hN (Matrix.ext fun a b => ?_)
      have := hmax (a, b) (Finset.mem_univ _)
      simpa [h] using this
    set N'' := N'.submatrix (Equiv.swap i (.inl ())) (Equiv.swap j (.inl ())) with hN''
    have h00 : N'' (.inl ()) (.inl ()) = N' i j := by simp [hN'']
    have key := (hasDiagonalForm_of_corner O ih N'' (by rwa [h00])
      (fun a b => h00.symm ▸
        hmax (Equiv.swap i (.inl ()) a, Equiv.swap j (.inl ()) b) (Finset.mem_univ _))).mul O
      (swapUnit O i (.inl ())) (swapUnit O j (.inl ()))
    rwa [ofIntegral_swapUnit_mul, mul_ofIntegral_swapUnit, hN'', submatrix_submatrix,
      submatrix_submatrix, show (Equiv.swap i (Sum.inl ())) ∘ (Equiv.swap i (Sum.inl ())) ∘ id = id
        from funext fun a => Equiv.swap_apply_self _ _ _,
      show (Equiv.swap j (Sum.inl ())) ∘ id ∘ (Equiv.swap j (Sum.inl ())) = id
        from funext fun a => Equiv.swap_apply_self _ _ _, submatrix_id_id] at key

end ShortProofs.QuiverStability

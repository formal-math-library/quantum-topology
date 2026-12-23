/-
The operator of a block sum of braid words built from an `R`-matrix.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.YangBaxter.OneTangle

/-!
# The `R`-matrix operator of a block sum of braid words

Let `R`, `R'` be operators on the tensor square of a free module `V` and `μ` an operator on
`V`.  A braid word on `m` strands acts on the `m`-th tensor power of `V`
(`YangBaxter.wordMatrix`), and closing up all its strands but the first through `μ` leaves an
operator on `V` (`YangBaxter.oneTangle`).

The block sum of a word `w₁` on `m + 1` strands and a word `w₂` on `n + 1` strands performs
`w₁` on the strands `0, …, m` and `w₂` on the strands `m, …, m + n`.  If the operator left by
`w₂` is a scalar `c`, the operator left by the block sum is `c` times the operator left by `w₁`:
closing the strands `m + 1, …, m + n` replaces the second block by the scalar `c` on the strand
`m`.  For an enhanced Yang–Baxter operator, whose one-strand operators are scalars, this is the
multiplicativity of the link invariant under connected sum.

* `YangBaxter.blockMatrix`: an operator on the tensor factors `s, …, s + n - 1` of a tensor
  power, as an operator on the whole tensor power.
* `YangBaxter.wordMatrix_map_shiftLetter`: the operator of a word moved `s` strands to the
  right.
* `YangBaxter.oneTangle_blockSum`: the operator on one strand left by a block sum.
-/

namespace YangBaxter

open Braid

variable {k : Type*} {N : ℕ}

section Block

variable {n M : ℕ}

/-- The labelling of `M` strands that has the labels `c` on the strands `s, …, s + n - 1` and
the labels of `a` on the other strands. -/
def setBlock (s : ℕ) (a : Fin M → Fin N) (c : Fin n → Fin N) : Fin M → Fin N :=
  fun j => if hj : s ≤ j.val ∧ j.val < s + n then c ⟨j.val - s, by omega⟩ else a j

variable {s : ℕ} (h : s + n ≤ M)

/-- The block of a labelling whose block has been set is the new block. -/
theorem tupleBlock_setBlock (a : Fin M → Fin N) (c : Fin n → Fin N) :
    tupleBlock s h (setBlock s a c) = c := by
  funext j
  have hj := j.isLt
  simp only [tupleBlock, setBlock]
  rw [dif_pos ⟨by simp, by simp⟩]
  exact congrArg c (Fin.ext (by simp))

/-- Setting a block does not change the labels outside the block. -/
theorem setBlock_apply_of_outside (a : Fin M → Fin N) (c : Fin n → Fin N) {j : Fin M}
    (hj : j.val < s ∨ s + n ≤ j.val) : setBlock s a c j = a j := by
  simp only [setBlock]
  rw [dif_neg (by omega)]

/-- A labelling that agrees with `a` outside the block is `a` with the block set. -/
theorem setBlock_tupleBlock {a c : Fin M → Fin N}
    (hc : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → c j = a j) :
    setBlock s a (tupleBlock s h c) = c := by
  funext j
  by_cases hj : s ≤ j.val ∧ j.val < s + n
  · simp only [setBlock, tupleBlock]
    rw [dif_pos hj]
    exact congrArg c (Fin.ext (by simp; omega))
  · rw [setBlock_apply_of_outside _ _ (by omega)]
    exact (hc j (by omega)).symm

/-- The matrix, in the basis of the labellings of `M` strands, of the operator that acts by the
matrix `A` on the tensor factors `s, …, s + n - 1` and by the identity on the other factors. -/
def blockMatrix [Zero k] (s : ℕ) (h : s + n ≤ M)
    (A : Matrix (Fin n → Fin N) (Fin n → Fin N) k) :
    Matrix (Fin M → Fin N) (Fin M → Fin N) k :=
  fun b a =>
    if ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = a j then
      A (tupleBlock s h b) (tupleBlock s h a)
    else 0

/-- The identity on a block of tensor factors is the identity. -/
theorem blockMatrix_one [Zero k] [One k] :
    blockMatrix s h (1 : Matrix (Fin n → Fin N) (Fin n → Fin N) k) = 1 := by
  ext b a
  simp only [blockMatrix, Matrix.one_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    by_cases h1 : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = a j
    · rw [if_pos h1, if_neg]
      intro h2
      apply hba
      rw [← setBlock_tupleBlock h h1, h2, setBlock_tupleBlock h fun _ _ => rfl]
    · rw [if_neg h1]

/-- Operators on a block of tensor factors are composed inside the block. -/
theorem blockMatrix_mul [Semiring k] (A B : Matrix (Fin n → Fin N) (Fin n → Fin N) k) :
    blockMatrix s h (A * B) = blockMatrix s h A * blockMatrix s h B := by
  ext b a
  rw [Matrix.mul_apply]
  simp only [blockMatrix]
  by_cases hba : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = a j
  · rw [if_pos hba, Matrix.mul_apply]
    refine Fintype.sum_of_injective (setBlock s a) ?_ _ _ ?_ ?_
    · intro c c' hcc
      have := congrArg (tupleBlock s h) hcc
      rwa [tupleBlock_setBlock, tupleBlock_setBlock] at this
    · intro c hc
      have hca : ¬ ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → c j = a j := fun hca =>
        hc ⟨tupleBlock s h c, setBlock_tupleBlock h hca⟩
      rw [if_neg hca, mul_zero]
    · intro c
      rw [if_pos fun j hj => by rw [setBlock_apply_of_outside _ _ hj]; exact hba j hj,
        if_pos fun j hj => setBlock_apply_of_outside _ _ hj, tupleBlock_setBlock]
  · rw [if_neg hba]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = c j
    · rw [if_pos h1, if_neg fun h2 => hba fun j hj => (h1 j hj).trans (h2 j hj), mul_zero]
    · rw [if_neg h1, zero_mul]

variable [Semiring k] (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)

/-- The matrix of a letter moved `s` strands to the right is the matrix of the letter on the
block of the strands `s, …, s + n - 1`. -/
theorem letterMatrix_shiftLetter (x : Fin (n - 1) × Bool) :
    letterMatrix R R' M (shiftLetter s h x) = blockMatrix s h (letterMatrix R R' n x) := by
  have hx := x.1.isLt
  have e1 : (shiftLetter s h x).1.val = s + x.1.val := rfl
  ext b a
  simp only [letterMatrix, blockMatrix]
  by_cases hc : ∀ j : Fin M, j.val ≠ (shiftLetter s h x).1.val →
      j.val ≠ (shiftLetter s h x).1.val + 1 → b j = a j
  · have h1 : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = a j := fun j hj =>
      hc j (by omega) (by omega)
    have h2 : ∀ j : Fin n, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 →
        tupleBlock s h b j = tupleBlock s h a j := fun j hj1 hj2 =>
      hc ⟨s + j.val, by have := j.isLt; omega⟩
        (show s + j.val ≠ (shiftLetter s h x).1.val by omega)
        (show s + j.val ≠ (shiftLetter s h x).1.val + 1 by omega)
    rw [if_pos hc, if_pos h1, if_pos h2]
    rfl
  · rw [if_neg hc]
    by_cases h1 : ∀ j : Fin M, (j.val < s ∨ s + n ≤ j.val) → b j = a j
    · rw [if_pos h1, if_neg]
      intro h2
      apply hc
      intro j hj1 hj2
      by_cases hin : s ≤ j.val ∧ j.val < s + n
      · have := h2 ⟨j.val - s, by omega⟩ (show j.val - s ≠ x.1.val by omega)
          (show j.val - s ≠ x.1.val + 1 by omega)
        simp only [tupleBlock] at this
        convert this using 2 <;> exact Fin.ext (by simp; omega)
      · exact h1 j (by omega)
    · rw [if_neg h1]

/-- **The operator of a word moved to the right.**  The operator of a word on `n` strands whose
letters are moved `s` strands to the right, among `M` strands, is the operator of the word on
the block of the tensor factors `s, …, s + n - 1`. -/
theorem wordMatrix_map_shiftLetter (w : List (Fin (n - 1) × Bool)) :
    wordMatrix R R' M (w.map (shiftLetter s h)) = blockMatrix s h (wordMatrix R R' n w) := by
  induction w with
  | nil =>
    simp only [wordMatrix, List.map_nil, List.prod_nil]
    exact (blockMatrix_one h).symm
  | cons x w ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, letterMatrix_shiftLetter, blockMatrix_mul]

end Block

section Join

variable {m n : ℕ}

/-- The labelling of `m + n + 1` strands made of a labelling of the strands `0, …, m` and a
labelling of the strands `m + 1, …, m + n`. -/
def joinLabel (b₁ : Fin (m + 1) → Fin N) (t : Fin n → Fin N) : Fin (m + n + 1) → Fin N :=
  fun j => if hj : j.val ≤ m then b₁ ⟨j.val, by omega⟩
    else t ⟨j.val - (m + 1), by have := j.isLt; omega⟩

/-- The labels of a joined labelling on the strands `0, …, m`. -/
theorem joinLabel_head (b₁ : Fin (m + 1) → Fin N) (t : Fin n → Fin N) (j : Fin (m + 1)) :
    joinLabel b₁ t ⟨j.val, by have := j.isLt; omega⟩ = b₁ j := by
  have hj := j.isLt
  simp only [joinLabel]
  rw [dif_pos (by omega)]

/-- The labels of a joined labelling on the strands `m + 1, …, m + n`. -/
theorem joinLabel_tail (b₁ : Fin (m + 1) → Fin N) (t : Fin n → Fin N) (i : Fin n) :
    joinLabel b₁ t ⟨m + 1 + i.val, by have := i.isLt; omega⟩ = t i := by
  simp only [joinLabel]
  rw [dif_neg (by omega)]
  exact congrArg t (Fin.ext (by simp))

/-- The first block of a joined labelling. -/
theorem tupleBlock_zero_joinLabel (b₁ : Fin (m + 1) → Fin N) (t : Fin n → Fin N) :
    tupleBlock 0 (by omega) (joinLabel b₁ t) = b₁ := by
  funext j
  have hj := j.isLt
  simp only [tupleBlock, joinLabel]
  rw [dif_pos (by omega)]
  exact congrArg b₁ (Fin.ext (by simp))

/-- The second block of a joined labelling: it begins with the last label of the first
block. -/
theorem tupleBlock_joinLabel (b₁ : Fin (m + 1) → Fin N) (t : Fin n → Fin N) :
    tupleBlock m (by omega) (joinLabel b₁ t) = Fin.cons (b₁ (Fin.last m)) t := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [tupleBlock, joinLabel, Fin.cons_zero]
    rw [dif_pos (by simp)]
    exact congrArg b₁ (Fin.ext (by simp))
  · simp only [tupleBlock, joinLabel, Fin.cons_succ]
    rw [dif_neg (by simp)]
    exact congrArg t (Fin.ext (by simp; omega))

/-- The labellings of `m + n + 1` strands are the pairs of a labelling of the strands
`0, …, m` and a labelling of the strands `m + 1, …, m + n`. -/
def joinLabelEquiv :
    (Fin (m + 1) → Fin N) × (Fin n → Fin N) ≃ (Fin (m + n + 1) → Fin N) where
  toFun p := joinLabel p.1 p.2
  invFun b := (tupleBlock 0 (by omega) b, tupleBlock (m + 1) (by omega) b)
  left_inv p := Prod.ext (tupleBlock_zero_joinLabel _ _)
    (funext fun i => joinLabel_tail p.1 p.2 i)
  right_inv b := funext fun j => by
    simp only [joinLabel, tupleBlock]
    split_ifs with hj
    · exact congrArg b (Fin.ext (by simp))
    · exact congrArg b (Fin.ext (by simp; omega))

/-- A sum over the labellings of `m + n + 1` strands as a double sum. -/
theorem sum_joinLabel [AddCommMonoid k] (F : (Fin (m + n + 1) → Fin N) → k) :
    ∑ b, F b = ∑ b₁ : Fin (m + 1) → Fin N, ∑ t : Fin n → Fin N, F (joinLabel b₁ t) := by
  rw [← Equiv.sum_comp joinLabelEquiv F, Fintype.sum_prod_type]
  rfl

/-- A product over `m + n + 1` strands, split after the strand `m`. -/
theorem prod_fin_add_add_one [CommMonoid k] (F : Fin (m + n + 1) → k) :
    ∏ j, F j = (∏ j : Fin (m + 1), F ⟨j.val, by have := j.isLt; omega⟩) *
      ∏ i : Fin n, F ⟨m + 1 + i.val, by have := i.isLt; omega⟩ := by
  have h : m + 1 + n = m + n + 1 := by omega
  rw [← Equiv.prod_comp (finCongr h) F, Fin.prod_univ_add]
  rfl

/-- An operator on the first block, between joined labellings. -/
theorem blockMatrix_zero_joinLabel [Zero k]
    (A : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) k) (b₁ c₁ : Fin (m + 1) → Fin N)
    (s u : Fin n → Fin N) :
    blockMatrix 0 (by omega : 0 + (m + 1) ≤ m + n + 1) A (joinLabel b₁ s) (joinLabel c₁ u) =
      if s = u then A b₁ c₁ else 0 := by
  simp only [blockMatrix]
  rw [tupleBlock_zero_joinLabel, tupleBlock_zero_joinLabel]
  by_cases hsu : s = u
  · rw [if_pos hsu, if_pos]
    intro j hj
    subst hsu
    simp only [joinLabel]
    rw [dif_neg (by omega), dif_neg (by omega)]
  · rw [if_neg hsu, if_neg]
    intro hc
    refine hsu (funext fun i => ?_)
    have := hc ⟨m + 1 + i.val, by have := i.isLt; omega⟩ (Or.inr (by simp))
    rwa [joinLabel_tail, joinLabel_tail] at this

/-- An operator on the second block, between joined labellings. -/
theorem blockMatrix_joinLabel [Zero k]
    (A : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) k) (c₁ a₁ : Fin (m + 1) → Fin N)
    (u t : Fin n → Fin N) :
    blockMatrix m (by omega : m + (n + 1) ≤ m + n + 1) A (joinLabel c₁ u) (joinLabel a₁ t) =
      if ∀ j : Fin (m + 1), j.val < m → c₁ j = a₁ j then
        A (Fin.cons (c₁ (Fin.last m)) u) (Fin.cons (a₁ (Fin.last m)) t)
      else 0 := by
  simp only [blockMatrix]
  rw [tupleBlock_joinLabel, tupleBlock_joinLabel]
  refine if_congr ⟨fun hc j hj => ?_, fun hc j hj => ?_⟩ rfl rfl
  · have := hc ⟨j.val, by omega⟩ (Or.inl hj)
    rwa [joinLabel_head, joinLabel_head] at this
  · have hj' : j.val < m := by have := j.isLt; omega
    have := hc ⟨j.val, by omega⟩ hj'
    rwa [← joinLabel_head c₁ u, ← joinLabel_head a₁ t] at this

variable [CommSemiring k] (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
  (μ : Matrix (Fin N) (Fin N) k)

/-- The operator on one strand left by a word on `n + 1` strands, as a sum over the labellings
of the `n` closed strands at the two ends of the word. -/
theorem oneTangle_apply_eq_sum_cons (w : List (Fin (n + 1 - 1) × Bool)) (x y : Fin N) :
    oneTangle R R' μ (n + 1) w x y = ∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N,
      wordMatrix R R' (n + 1) w (Fin.cons x s) (Fin.cons y t) * ∏ i, μ (t i) (s i) := by
  classical
  unfold oneTangle
  have hprod : ∀ (x' y' : Fin N) (s t : Fin n → Fin N),
      (∏ j : Fin (n + 1), if j.val = 0 then 1
        else μ ((Fin.cons y' t : Fin (n + 1) → Fin N) j)
          ((Fin.cons x' s : Fin (n + 1) → Fin N) j)) = ∏ i, μ (t i) (s i) := by
    intro x' y' s t
    rw [Fin.prod_univ_succ]
    simp
  have hcond : ∀ (x' y' : Fin N) (s t : Fin n → Fin N),
      (∀ j : Fin (n + 1), j.val = 0 → (Fin.cons x' s : Fin (n + 1) → Fin N) j = x ∧
        (Fin.cons y' t : Fin (n + 1) → Fin N) j = y) ↔ x' = x ∧ y' = y := by
    intro x' y' s t
    constructor
    · intro hc
      simpa using hc 0 rfl
    · rintro ⟨rfl, rfl⟩ j hj
      have hj0 : j = 0 := Fin.ext hj
      subst hj0
      simp
  have hre : ∀ F : (Fin (n + 1) → Fin N) → k,
      ∑ b, F b = ∑ x' : Fin N, ∑ s : Fin n → Fin N, F (Fin.cons x' s) := by
    intro F
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Fin N) F, Fintype.sum_prod_type]
    rfl
  rw [hre, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hre, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos ((hcond x y s t).2 ⟨rfl, rfl⟩), hprod]
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg fun hc => hy' ((hcond x y' s t).1 hc).2]
    · intro hy
      exact absurd (Finset.mem_univ _) hy
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro hc
    exact hx' (by simpa using (hc 0 rfl).1)
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- **The operator on one strand left by a block sum.**  If closing up all strands but the
first of a word `w₂` leaves the scalar operator `c`, then closing up all strands but the first
of the block sum of `w₁` and `w₂` leaves `c` times the operator left by `w₁`. -/
theorem oneTangle_blockSum (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) {c : k}
    (h₂ : oneTangle R R' μ (n + 1) w₂ = c • (1 : Matrix (Fin N) (Fin N) k)) :
    oneTangle R R' μ (m + n + 1) (blockSum w₁ w₂) = c • oneTangle R R' μ (m + 1) w₁ := by
  classical
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul]
  have hW : wordMatrix R R' (m + n + 1) (blockSum w₁ w₂) =
      blockMatrix 0 (by omega) (wordMatrix R R' (m + 1) w₁) *
        blockMatrix m (by omega) (wordMatrix R R' (n + 1) w₂) := by
    unfold blockSum
    rw [wordMatrix_append, wordMatrix_map_shiftLetter, wordMatrix_map_shiftLetter]
  -- the entries of the operator of the block sum between joined labellings
  have hentry : ∀ (b₁ a₁ : Fin (m + 1) → Fin N) (s t : Fin n → Fin N),
      wordMatrix R R' (m + n + 1) (blockSum w₁ w₂) (joinLabel b₁ s) (joinLabel a₁ t) =
        ∑ c₁ : Fin (m + 1) → Fin N, wordMatrix R R' (m + 1) w₁ b₁ c₁ *
          if ∀ j : Fin (m + 1), j.val < m → c₁ j = a₁ j then
            wordMatrix R R' (n + 1) w₂ (Fin.cons (c₁ (Fin.last m)) s)
              (Fin.cons (a₁ (Fin.last m)) t)
          else 0 := by
    intro b₁ a₁ s t
    rw [hW, Matrix.mul_apply, sum_joinLabel]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single s]
    · rw [blockMatrix_zero_joinLabel, if_pos rfl, blockMatrix_joinLabel]
    · intro u _ hu
      rw [blockMatrix_zero_joinLabel, if_neg (Ne.symm hu), zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  -- the factors of `μ` on the closed strands
  have hprod : ∀ (b₁ a₁ : Fin (m + 1) → Fin N) (s t : Fin n → Fin N),
      (∏ j : Fin (m + n + 1), if j.val = 0 then 1
        else μ (joinLabel a₁ t j) (joinLabel b₁ s j)) =
      (∏ j : Fin (m + 1), if j.val = 0 then 1 else μ (a₁ j) (b₁ j)) * ∏ i, μ (t i) (s i) := by
    intro b₁ a₁ s t
    rw [prod_fin_add_add_one]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [joinLabel_head, joinLabel_head]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [if_neg (by simp), joinLabel_tail, joinLabel_tail]
  -- the condition on the open strand
  have hcond : ∀ (b₁ a₁ : Fin (m + 1) → Fin N) (s t : Fin n → Fin N),
      (∀ j : Fin (m + n + 1), j.val = 0 → joinLabel b₁ s j = i ∧ joinLabel a₁ t j = l) ↔
        ∀ j : Fin (m + 1), j.val = 0 → b₁ j = i ∧ a₁ j = l := by
    intro b₁ a₁ s t
    constructor
    · intro hc j hj
      have := hc ⟨j.val, by have := j.isLt; omega⟩ hj
      rwa [joinLabel_head, joinLabel_head] at this
    · intro hc j hj
      have := hc ⟨j.val, by omega⟩ hj
      rwa [← joinLabel_head b₁ s, ← joinLabel_head a₁ t] at this
  -- the operator left by the second word, between the labels of the common strand
  have hQ : ∀ x y : Fin N, (∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N,
      wordMatrix R R' (n + 1) w₂ (Fin.cons x s) (Fin.cons y t) * ∏ i, μ (t i) (s i)) =
        if x = y then c else 0 := by
    intro x y
    rw [← oneTangle_apply_eq_sum_cons, h₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  unfold oneTangle
  rw [sum_joinLabel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  have hswap : (∑ s : Fin n → Fin N, ∑ a : Fin (m + n + 1) → Fin N,
      if ∀ j : Fin (m + n + 1), j.val = 0 → joinLabel b₁ s j = i ∧ a j = l then
        wordMatrix R R' (m + n + 1) (blockSum w₁ w₂) (joinLabel b₁ s) a *
          ∏ j : Fin (m + n + 1), if j.val = 0 then 1 else μ (a j) (joinLabel b₁ s j)
      else 0) =
      ∑ a₁ : Fin (m + 1) → Fin N, ∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N,
        if ∀ j : Fin (m + n + 1), j.val = 0 → joinLabel b₁ s j = i ∧ joinLabel a₁ t j = l then
          wordMatrix R R' (m + n + 1) (blockSum w₁ w₂) (joinLabel b₁ s) (joinLabel a₁ t) *
            ∏ j : Fin (m + n + 1), if j.val = 0 then 1
              else μ (joinLabel a₁ t j) (joinLabel b₁ s j)
        else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_joinLabel]
  rw [hswap]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  by_cases hC : ∀ j : Fin (m + 1), j.val = 0 → b₁ j = i ∧ a₁ j = l
  · rw [if_pos hC]
    have hterm : ∀ s t : Fin n → Fin N,
        (if ∀ j : Fin (m + n + 1), j.val = 0 → joinLabel b₁ s j = i ∧ joinLabel a₁ t j = l then
          wordMatrix R R' (m + n + 1) (blockSum w₁ w₂) (joinLabel b₁ s) (joinLabel a₁ t) *
            ∏ j : Fin (m + n + 1), if j.val = 0 then 1
              else μ (joinLabel a₁ t j) (joinLabel b₁ s j)
        else 0) =
        ∑ c₁ : Fin (m + 1) → Fin N,
          if ∀ j : Fin (m + 1), j.val < m → c₁ j = a₁ j then
            (wordMatrix R R' (m + 1) w₁ b₁ c₁ *
              ∏ j : Fin (m + 1), if j.val = 0 then 1 else μ (a₁ j) (b₁ j)) *
            (wordMatrix R R' (n + 1) w₂ (Fin.cons (c₁ (Fin.last m)) s)
              (Fin.cons (a₁ (Fin.last m)) t) * ∏ i, μ (t i) (s i))
          else 0 := by
      intro s t
      rw [if_pos ((hcond b₁ a₁ s t).2 hC), hentry, hprod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      split_ifs
      · ring
      · ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hterm s t]
    have hsw : ∀ g : (Fin (m + 1) → Fin N) → (Fin n → Fin N) → (Fin n → Fin N) → k,
        (∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N, ∑ c₁ : Fin (m + 1) → Fin N, g c₁ s t) =
          ∑ c₁ : Fin (m + 1) → Fin N, ∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N, g c₁ s t := by
      intro g
      calc (∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N, ∑ c₁ : Fin (m + 1) → Fin N, g c₁ s t)
          = ∑ s : Fin n → Fin N, ∑ c₁ : Fin (m + 1) → Fin N, ∑ t : Fin n → Fin N, g c₁ s t :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ c₁ : Fin (m + 1) → Fin N, ∑ s : Fin n → Fin N, ∑ t : Fin n → Fin N, g c₁ s t :=
            Finset.sum_comm
    rw [hsw, Finset.sum_eq_single a₁]
    · simp only [implies_true, if_true, ← Finset.mul_sum]
      rw [hQ, if_pos rfl]
      ring
    · intro c₁ _ hc₁
      by_cases hca : ∀ j : Fin (m + 1), j.val < m → c₁ j = a₁ j
      · have hlast : c₁ (Fin.last m) ≠ a₁ (Fin.last m) := by
          intro hl
          refine hc₁ (funext fun j => ?_)
          by_cases hj : j.val < m
          · exact hca j hj
          · have hj' : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
            rw [hj', hl]
        simp only [if_pos hca, ← Finset.mul_sum]
        rw [hQ, if_neg hlast, mul_zero]
      · simp only [if_neg hca, Finset.sum_const_zero]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  · rw [if_neg hC, mul_zero]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg fun hc => hC ((hcond b₁ a₁ s t).1 hc)]

end Join

end YangBaxter

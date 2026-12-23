/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Transport

/-!
# One more cell: the transfer matrix of a connection, one level up

For a `Subfactor.Connection` `γ` from `K` to `L`, the transfer matrix `γ.ampMat (n + 1)` of
`n + 1` cells is the transfer matrix of `n` cells followed by the matrix `γ.cellMat n` of the last
cell, once the last edge of the path of `L` is split off (`Subfactor.Connection.ampMat_succ`).
Hence conjugation by the transfer matrices turns the inclusion of the level `n` into the level
`n + 1` into the conjugation `Subfactor.Connection.stepMat` by the last cells.

## Main definitions

* `Subfactor.StringGraph.inclMat`: the inclusion into the next level of a rectangular matrix of
  matrices on the paths, entrywise.
* `Subfactor.Connection.cellMat`: the matrix of the last cell.
* `Subfactor.Connection.stepMat`: conjugation by the last cells.

## Main results

* `Subfactor.Connection.ampMat_succ`.
* `Subfactor.Connection.conjTranspose_ampMat_mul_inclMat_mul_ampMat`: `T'⋆ (incl Y) T` at the
  level `n + 1` is the step of `T'⋆ Y T` at the level `n`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

/-- A sum over triples `((p, e), w)` of a function that vanishes unless `p` and `w` have given
values is a sum over `e`. -/
theorem sum_prod_prod_ite {P E V M : Type*} [Fintype P] [Fintype E] [Fintype V] [DecidableEq P]
    [DecidableEq V] [AddCommMonoid M] (p : P) (w : V) (F : (P × E) × V → M) :
    ∑ a, (if a.1.1 = p ∧ a.2 = w then F a else 0) = ∑ e, F ((p, e), w) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro w' _ hw'
      rw [if_neg fun h => hw' h.2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p' _ hp'
    exact Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun w' _ => if_neg fun h => hp' h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

namespace StringGraph

variable (L : StringGraph) (J J' : Type*) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  (n : ℕ)

/-- The matrix that splits a path of length `n + 1` into its initial part and its end point. -/
def extMat : Matrix (J × L.Path (n + 1)) ((J × L.Path n) × L.V) ℂ :=
  Matrix.of fun q a => if a = ((q.1, q.2.init), q.2.last) then 1 else 0

variable {J}

omit [Fintype J] in
/-- The entries of the splitting matrix. -/
theorem extMat_apply (q : J × L.Path (n + 1)) (a : (J × L.Path n) × L.V) :
    L.extMat J n q a = if a = ((q.1, q.2.init), q.2.last) then 1 else 0 :=
  rfl

/-- Multiplying by the splitting matrix on the left splits the row index. -/
theorem extMat_mul_apply {I : Type*} (X : Matrix ((J × L.Path n) × L.V) I ℂ)
    (q : J × L.Path (n + 1)) (i : I) :
    (L.extMat J n * X) q i = X ((q.1, q.2.init), q.2.last) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((q.1, q.2.init), q.2.last)]
  · rw [extMat_apply, if_pos rfl, one_mul]
  · intro a _ ha
    rw [extMat_apply, if_neg ha, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Multiplying by the transpose of the splitting matrix on the right splits the column index. -/
theorem mul_transpose_extMat_apply {I : Type*} (X : Matrix I ((J × L.Path n) × L.V) ℂ) (i : I)
    (q : J × L.Path (n + 1)) :
    (X * (L.extMat J n)ᵀ) i q = X i ((q.1, q.2.init), q.2.last) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((q.1, q.2.init), q.2.last)]
  · rw [Matrix.transpose_apply, extMat_apply, if_pos rfl, mul_one]
  · intro a _ ha
    rw [Matrix.transpose_apply, extMat_apply, if_neg ha, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype J] in
/-- The splitting matrix is real. -/
theorem conjTranspose_transpose_extMat : (L.extMat J n)ᵀᴴ = L.extMat J n := by
  ext q a
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, extMat_apply]
  split_ifs
  · exact star_one ℂ
  · exact star_zero ℂ

/-- The splitting matrix is an isometry onto the pairs of a path and a neighbour of its end
point. -/
theorem transpose_extMat_mul_extMat_mul_apply {I : Type*}
    (X : Matrix ((J × L.Path n) × L.V) I ℂ) (a : (J × L.Path n) × L.V) (i : I) :
    ((L.extMat J n)ᵀ * (L.extMat J n * X)) a i = if L.adj a.1.2.last a.2 then X a i else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, extMat_mul_apply, extMat_apply]
  by_cases h : L.adj a.1.2.last a.2
  · rw [if_pos h, Finset.sum_eq_single (a.1.1, a.1.2.snoc a.2 h)]
    · have h1 : a = ((a.1.1, (a.1.2.snoc a.2 h).init), (a.1.2.snoc a.2 h).last) := by
        rw [Path.init_snoc, Path.last_snoc]
      rw [if_pos h1, one_mul, ← h1]
    · intro q _ hq
      have h1 : ¬ a = ((q.1, q.2.init), q.2.last) := by
        intro ha
        have ha1 : a.1.1 = q.1 := congrArg (fun x => x.1.1) ha
        have ha2 : a.1.2 = q.2.init := congrArg (fun x => x.1.2) ha
        have ha3 : a.2 = q.2.last := congrArg (fun x => x.2) ha
        refine hq (Prod.ext ha1.symm (Path.eq_iff_init_last.mpr ⟨?_, ?_⟩))
        · rw [Path.init_snoc, ha2]
        · rw [Path.last_snoc, ha3]
      rw [if_neg h1, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h1 : ¬ a = ((q.1, q.2.init), q.2.last) := by
      intro ha
      have ha2 : a.1.2 = q.2.init := congrArg (fun x => x.1.2) ha
      have ha3 : a.2 = q.2.last := congrArg (fun x => x.2) ha
      refine h ?_
      rw [ha2, ha3]
      exact q.2.adj_init_last
    rw [if_neg h1, zero_mul]

variable {J' n}

/-- The inclusion into the next level of a rectangular matrix of matrices on the paths: the
entrywise form of `Subfactor.StringGraph.inclSucc`. -/
def inclMat (Y : Matrix (J' × L.Path n) (J × L.Path n) ℂ) :
    Matrix (J' × L.Path (n + 1)) (J × L.Path (n + 1)) ℂ :=
  Matrix.of fun q q' => if q.2.last = q'.2.last then Y (q.1, q.2.init) (q'.1, q'.2.init) else 0

omit [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] in
/-- The entries of the inclusion into the next level. -/
theorem inclMat_apply (Y : Matrix (J' × L.Path n) (J × L.Path n) ℂ) (q : J' × L.Path (n + 1))
    (q' : J × L.Path (n + 1)) :
    L.inclMat Y q q' = if q.2.last = q'.2.last then Y (q.1, q.2.init) (q'.1, q'.2.init) else 0 :=
  rfl

/-- The inclusion into the next level through the splitting matrices. -/
theorem inclMat_eq (Y : Matrix (J' × L.Path n) (J × L.Path n) ℂ) :
    L.inclMat Y =
      L.extMat J' n * ((Y ⊗ₖ (1 : Matrix L.V L.V ℂ)) * (L.extMat J n)ᵀ) := by
  ext q q'
  rw [extMat_mul_apply, mul_transpose_extMat_apply, kronecker_apply, Matrix.one_apply,
    inclMat_apply, mul_ite, mul_one, mul_zero]

end StringGraph

namespace Connection

variable {K L : StringGraph} (γ γ' : Connection K L) (n : ℕ)

/-- The matrix of the last cell: from the triples of a path of `K` of length `n`, a vertical edge
and a vertex of `L` to the pairs of a path of `K` of length `n + 1` and a vertical edge. -/
def cellMat : Matrix ((K.Path n × γ.E) × L.V) (K.Path (n + 1) × γ.E) ℂ :=
  Matrix.of fun a p =>
    if a.1.1 = p.1.init ∧ a.2 = γ.t p.2 then (if γ.s p.2 = p.1.last then γ.W a.1.2 p.2 else 0)
    else 0

/-- The entries of the matrix of the last cell. -/
theorem cellMat_apply (a : (K.Path n × γ.E) × L.V) (p : K.Path (n + 1) × γ.E) :
    γ.cellMat n a p =
      if a.1.1 = p.1.init ∧ a.2 = γ.t p.2 then (if γ.s p.2 = p.1.last then γ.W a.1.2 p.2 else 0)
      else 0 :=
  rfl

/-- The entries of the transfer matrix of `n` cells followed by the last cell. -/
theorem kronecker_ampMat_mul_cellMat_apply (a : (γ.E × L.Path n) × L.V)
    (p : K.Path (n + 1) × γ.E) :
    ((γ.ampMat n ⊗ₖ (1 : Matrix L.V L.V ℂ)) * γ.cellMat n) a p =
      if γ.s p.2 = p.1.last ∧ γ.t p.2 = a.2 then
        ∑ f, γ.amp p.1.init a.1.2 a.1.1 f * γ.W f p.2 else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ b : (K.Path n × γ.E) × L.V,
      (γ.ampMat n ⊗ₖ (1 : Matrix L.V L.V ℂ)) a b * γ.cellMat n b p =
        if b.1.1 = p.1.init ∧ b.2 = γ.t p.2 then
          (if γ.s p.2 = p.1.last ∧ γ.t p.2 = a.2 then
            γ.amp b.1.1 a.1.2 a.1.1 b.1.2 * γ.W b.1.2 p.2 else 0)
        else 0 := by
    intro b
    rw [kronecker_apply, cellMat_apply, ampMat_apply, Matrix.one_apply]
    by_cases hb : b.1.1 = p.1.init ∧ b.2 = γ.t p.2
    · simp only [if_pos hb]
      by_cases hc : γ.s p.2 = p.1.last ∧ γ.t p.2 = a.2
      · have h2 : a.2 = b.2 := hc.2.symm.trans hb.2.symm
        rw [if_pos hc, if_pos hc.1, if_pos h2, mul_one]
      · rw [if_neg hc]
        by_cases hs : γ.s p.2 = p.1.last
        · have h2 : ¬ a.2 = b.2 := fun h => hc ⟨hs, hb.2.symm.trans h.symm⟩
          rw [if_neg h2, mul_zero, zero_mul]
        · rw [if_neg hs, mul_zero]
    · simp only [if_neg hb, mul_zero]
  rw [Finset.sum_congr rfl fun b _ => h1 b, sum_prod_prod_ite]
  by_cases hc : γ.s p.2 = p.1.last ∧ γ.t p.2 = a.2
  · simp only [if_pos hc]
  · simp only [if_neg hc, Finset.sum_const_zero]

/-- One more cell: the transfer matrix of `n + 1` cells is the transfer matrix of `n` cells
followed by the last cell. -/
theorem ampMat_succ :
    γ.ampMat (n + 1) =
      L.extMat γ.E n * ((γ.ampMat n ⊗ₖ (1 : Matrix L.V L.V ℂ)) * γ.cellMat n) := by
  ext q p
  rw [StringGraph.extMat_mul_apply, kronecker_ampMat_mul_cellMat_apply, ampMat_apply, amp_succ]

/-- The transfer matrix of `n + 1` cells, with the last edge of the lower path split off. -/
theorem transpose_extMat_mul_ampMat_succ :
    (L.extMat γ.E n)ᵀ * γ.ampMat (n + 1) =
      (γ.ampMat n ⊗ₖ (1 : Matrix L.V L.V ℂ)) * γ.cellMat n := by
  ext a p
  rw [ampMat_succ, StringGraph.transpose_extMat_mul_extMat_mul_apply]
  by_cases h : L.adj a.1.2.last a.2
  · rw [if_pos h]
  · rw [if_neg h, kronecker_ampMat_mul_cellMat_apply]
    by_cases hc : γ.s p.2 = p.1.last ∧ γ.t p.2 = a.2
    · rw [if_pos hc]
      refine (Finset.sum_eq_zero fun f _ => ?_).symm
      by_cases hf : γ.t f = a.1.2.last
      · rw [γ.W_eq_zero f p.2 fun hh => h (by rw [← hf, ← hc.2]; exact hh.2), mul_zero]
      · rw [γ.amp_eq_zero_of_t_ne hf, zero_mul]
    · rw [if_neg hc]

/-- The entries of a product with the matrix of the last cell on the right. -/
theorem mul_cellMat_apply {J : Type*} [Fintype J] (X : Matrix J ((K.Path n × γ.E) × L.V) ℂ)
    (j : J) (p : K.Path (n + 1) × γ.E) :
    (X * γ.cellMat n) j p =
      if γ.s p.2 = p.1.last then ∑ e, X j ((p.1.init, e), γ.t p.2) * γ.W e p.2 else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ a : (K.Path n × γ.E) × L.V, X j a * γ.cellMat n a p =
      if a.1.1 = p.1.init ∧ a.2 = γ.t p.2 then
        (if γ.s p.2 = p.1.last then X j a * γ.W a.1.2 p.2 else 0) else 0 := by
    intro a
    rw [cellMat_apply]
    by_cases ha : a.1.1 = p.1.init ∧ a.2 = γ.t p.2
    · simp only [if_pos ha]
      by_cases hs : γ.s p.2 = p.1.last
      · rw [if_pos hs, if_pos hs]
      · rw [if_neg hs, if_neg hs, mul_zero]
    · simp only [if_neg ha, mul_zero]
  rw [Finset.sum_congr rfl fun a _ => h1 a, sum_prod_prod_ite]
  by_cases hs : γ.s p.2 = p.1.last
  · simp only [if_pos hs]
  · simp only [if_neg hs, Finset.sum_const_zero]

/-- The entries of a product with the adjoint of the matrix of the last cell on the left. -/
theorem conjTranspose_cellMat_mul_apply {J : Type*} [Fintype J]
    (X : Matrix ((K.Path n × γ.E) × L.V) J ℂ) (p : K.Path (n + 1) × γ.E) (j : J) :
    ((γ.cellMat n)ᴴ * X) p j =
      if γ.s p.2 = p.1.last then ∑ e, conj (γ.W e p.2) * X ((p.1.init, e), γ.t p.2) j else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ a : (K.Path n × γ.E) × L.V, (γ.cellMat n)ᴴ p a * X a j =
      if a.1.1 = p.1.init ∧ a.2 = γ.t p.2 then
        (if γ.s p.2 = p.1.last then conj (γ.W a.1.2 p.2) * X a j else 0) else 0 := by
    intro a
    rw [Matrix.conjTranspose_apply, cellMat_apply]
    by_cases ha : a.1.1 = p.1.init ∧ a.2 = γ.t p.2
    · simp only [if_pos ha]
      by_cases hs : γ.s p.2 = p.1.last
      · rw [if_pos hs, if_pos hs]
        rfl
      · rw [if_neg hs, if_neg hs, star_zero, zero_mul]
    · simp only [if_neg ha, star_zero, zero_mul]
  rw [Finset.sum_congr rfl fun a _ => h1 a, sum_prod_prod_ite]
  by_cases hs : γ.s p.2 = p.1.last
  · simp only [if_pos hs]
  · simp only [if_neg hs, Finset.sum_const_zero]

variable {γ γ' n} in
/-- The step of a matrix on the pairs of a path of `K` and a vertical edge to the next level:
conjugation by the last cells. -/
def stepMat (M : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ) :
    Matrix (K.Path (n + 1) × γ'.E) (K.Path (n + 1) × γ.E) ℂ :=
  (γ'.cellMat n)ᴴ * (M ⊗ₖ (1 : Matrix L.V L.V ℂ)) * γ.cellMat n

variable {γ γ' n} in
/-- The entries of the step of a matrix. -/
theorem stepMat_apply (M : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ)
    (p : K.Path (n + 1) × γ'.E) (p' : K.Path (n + 1) × γ.E) :
    stepMat M p p' =
      if γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p'.1.last ∧ γ'.t p.2 = γ.t p'.2 then
        ∑ f₁, ∑ e₁, conj (γ'.W f₁ p.2) * M (p.1.init, f₁) (p'.1.init, e₁) * γ.W e₁ p'.2
      else 0 := by
  rw [stepMat, mul_cellMat_apply]
  simp only [conjTranspose_cellMat_mul_apply, kronecker_apply, Matrix.one_apply]
  by_cases hc : γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p'.1.last ∧ γ'.t p.2 = γ.t p'.2
  · rw [if_pos hc, if_pos hc.2.1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [if_pos hc.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [if_pos hc.2.2, mul_one, mul_assoc]
  · rw [if_neg hc]
    by_cases hs' : γ.s p'.2 = p'.1.last
    · rw [if_pos hs']
      refine Finset.sum_eq_zero fun e₁ _ => ?_
      by_cases hs : γ'.s p.2 = p.1.last
      · have ht : ¬ γ'.t p.2 = γ.t p'.2 := fun h => hc ⟨hs, hs', h⟩
        simp only [if_neg ht, mul_zero, Finset.sum_const_zero, ite_self, zero_mul]
      · rw [if_neg hs, zero_mul]
    · rw [if_neg hs']

variable {γ γ' n} in
/-- **One more cell.** Conjugating by the transfer matrices commutes with passing to the next
level: `T'⋆ (incl Y) T` at the level `n + 1` is the step of `T'⋆ Y T` at the level `n`. -/
theorem conjTranspose_ampMat_mul_inclMat_mul_ampMat
    (Y : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ) :
    (γ'.ampMat (n + 1))ᴴ * L.inclMat Y * γ.ampMat (n + 1) =
      stepMat ((γ'.ampMat n)ᴴ * Y * γ.ampMat n) := by
  have hL : (γ'.ampMat (n + 1))ᴴ * L.extMat γ'.E n =
      (γ'.cellMat n)ᴴ * ((γ'.ampMat n)ᴴ ⊗ₖ (1 : Matrix L.V L.V ℂ)) := by
    have h := congrArg conjTranspose (γ'.transpose_extMat_mul_ampMat_succ n)
    rwa [conjTranspose_mul, conjTranspose_mul, L.conjTranspose_transpose_extMat,
      conjTranspose_kronecker, conjTranspose_one] at h
  calc (γ'.ampMat (n + 1))ᴴ * L.inclMat Y * γ.ampMat (n + 1)
      = (γ'.ampMat (n + 1))ᴴ * L.extMat γ'.E n * (Y ⊗ₖ (1 : Matrix L.V L.V ℂ)) *
          ((L.extMat γ.E n)ᵀ * γ.ampMat (n + 1)) := by
        rw [L.inclMat_eq]
        simp only [Matrix.mul_assoc]
    _ = (γ'.cellMat n)ᴴ * (((γ'.ampMat n)ᴴ ⊗ₖ (1 : Matrix L.V L.V ℂ)) *
          (Y ⊗ₖ (1 : Matrix L.V L.V ℂ)) * (γ.ampMat n ⊗ₖ (1 : Matrix L.V L.V ℂ))) *
          γ.cellMat n := by
        rw [hL, γ.transpose_extMat_mul_ampMat_succ n]
        simp only [Matrix.mul_assoc]
    _ = stepMat ((γ'.ampMat n)ᴴ * Y * γ.ampMat n) := by
        rw [stepMat, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

end Connection

end Subfactor

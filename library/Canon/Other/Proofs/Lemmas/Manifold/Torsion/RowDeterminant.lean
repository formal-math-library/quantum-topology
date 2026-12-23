import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SubcomplexTorsion
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants of lists of row vectors

The determinant of a list of `n` vectors in `F ^ n`, with the effect of exchanging two adjacent
blocks, of a change of a block by a matrix, and of a triangular splitting of the coordinates.

## Main results

* `Canon.rowDet_swap`: exchanging adjacent blocks of `a` and `b` vectors gives `(-1) ^ (a * b)`.
* `Canon.rowDet_combine`: a block changed by a matrix gives its determinant.
* `Canon.rowDet_blocks`: vectors supported in the first coordinates, followed by the others.
-/

noncomputable section

open Matrix

namespace Canon

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The determinant of the matrix with the given rows, zero if their number is not `n`. -/
def rowDet (l : List (Fin n → F)) : F :=
  if h : l.length = n then (Matrix.of fun i : Fin n => l[(i : ℕ)]'(i.2.trans_eq h.symm)).det else 0

theorem rowDet_ofFn {k : ℕ} (v : Fin k → Fin n → F) (h : k = n) :
    rowDet (List.ofFn v) = (Matrix.of fun i => v (Fin.cast h.symm i)).det := by
  subst h
  simp [rowDet]

theorem rowDet_of_length_ne {l : List (Fin n → F)} (h : l.length ≠ n) : rowDet l = 0 :=
  dif_neg h

private theorem rowDet_adjacent (u x : List (Fin n → F)) (a b : Fin n → F) :
    rowDet (u ++ a :: b :: x) = -rowDet (u ++ b :: a :: x) := by
  by_cases h : (u ++ a :: b :: x).length = n
  · have h' : (u ++ b :: a :: x).length = n := by simpa using h
    have hlt : u.length + 1 < n := by simp at h; omega
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨u.length, by omega⟩ ⟨u.length + 1, hlt⟩
    rw [rowDet, dif_pos h, rowDet, dif_pos h']
    have e : (Matrix.of fun i : Fin n => (u ++ a :: b :: x)[(i : ℕ)]'(i.2.trans_eq h.symm)) =
        (Matrix.of fun i : Fin n => (u ++ b :: a :: x)[(i : ℕ)]'(i.2.trans_eq
          h'.symm)).submatrix σ id := by
      refine Matrix.ext fun i j => ?_
      show ((u ++ a :: b :: x)[(i : ℕ)]'(i.2.trans_eq h.symm)) j =
        ((u ++ b :: a :: x)[(σ i : ℕ)]'((σ i).2.trans_eq h'.symm)) j
      refine congrFun ?_ j
      rcases lt_trichotomy (i : ℕ) u.length with hi | hi | hi
      · have : σ i = i := Equiv.swap_apply_of_ne_of_ne (fun h => by simp [h] at hi)
          fun h => by simp [h] at hi
        simp [this, List.getElem_append_left hi]
      · have : σ i = ⟨u.length + 1, hlt⟩ := by
          rw [show i = ⟨u.length, by omega⟩ from Fin.ext hi]; exact Equiv.swap_apply_left _ _
        simp [this, hi, List.getElem_append_right]
      · rcases Nat.lt_or_ge (i : ℕ) (u.length + 2) with hi' | hi'
        · have hi₁ : (i : ℕ) = u.length + 1 := by omega
          have : σ i = ⟨u.length, by omega⟩ :=
            (congrArg σ (Fin.ext hi₁ : i = ⟨u.length + 1, hlt⟩)).trans (Equiv.swap_apply_right _ _)
          simp [this, hi₁, List.getElem_append_right]
        · have : σ i = i := Equiv.swap_apply_of_ne_of_ne (fun h => by simp [h] at hi')
            fun h => by simp [h] at hi'
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hi'
          simp only [this, hc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [show u.length + 2 + c - u.length = c + 2 by omega]
    rw [e, Matrix.det_permute, Equiv.Perm.sign_swap (by simp)]
    simp
  · rw [rowDet_of_length_ne h, rowDet_of_length_ne (by simpa using h), neg_zero]

private theorem rowDet_move (u w x : List (Fin n → F)) (a : Fin n → F) :
    rowDet (u ++ a :: w ++ x) = (-1) ^ w.length * rowDet (u ++ w ++ a :: x) := by
  induction w generalizing u with
  | nil => simp
  | cons b w ih =>
    have := ih (u ++ [b])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    rw [rowDet_adjacent, this, List.length_cons, pow_succ]
    ring

/-- Exchanging two adjacent blocks. -/
theorem rowDet_swap (u v w x : List (Fin n → F)) :
    rowDet (u ++ v ++ w ++ x) = (-1) ^ (v.length * w.length) * rowDet (u ++ w ++ v ++ x) := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih =>
    have h₁ := ih (u ++ [a])
    have h₂ := rowDet_move u w (v ++ x) a
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
    rw [h₁, h₂, List.length_cons, Nat.succ_mul, pow_add, mul_assoc]

/-- A block of the rows replaced by combinations of its vectors. -/
theorem rowDet_combine (pre suf : List (Fin n → F)) {a : ℕ} (M : Matrix (Fin a) (Fin a) F)
    (u v : Fin a → Fin n → F) (h : ∀ i, v i = ∑ j, M i j • u j) :
    rowDet (pre ++ List.ofFn v ++ suf) = M.det * rowDet (pre ++ List.ofFn u ++ suf) := by
  have e : ∀ w : Fin a → Fin n → F, rowDet (pre ++ List.ofFn w ++ suf) =
      (-1) ^ (pre.length * a) * rowDet (List.ofFn w ++ (pre ++ suf)) := fun w => by
    simpa using rowDet_swap [] pre (List.ofFn w) suf
  suffices H : rowDet (List.ofFn v ++ (pre ++ suf)) =
      M.det * rowDet (List.ofFn u ++ (pre ++ suf)) by
    rw [e, e, H]; ring
  obtain ⟨b, x, hx⟩ : ∃ (b : ℕ) (x : Fin b → Fin n → F), pre ++ suf = List.ofFn x :=
    ⟨_, fun i => (pre ++ suf)[i], List.ofFn_getElem.symm⟩
  rw [hx, ← List.ofFn_fin_append, ← List.ofFn_fin_append]
  by_cases hn : a + b = n
  · subst hn
    rw [rowDet_ofFn _ rfl, rowDet_ofFn _ rfl]
    have hmul : (Matrix.of fun i => Fin.append v x i) =
        (Matrix.fromBlocks M 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          Matrix.of fun i => Fin.append u x i := by
      ext i l
      rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
      cases i using Fin.addCases <;>
        simp [Fintype.sum_sum_type, h, Matrix.one_apply, Finset.sum_apply]
    simp only [Fin.cast_eq_self]
    rw [hmul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  · rw [rowDet_of_length_ne (by simpa using hn), rowDet_of_length_ne (by simpa using hn),
      mul_zero]

/-- A block of combinations, their coefficients read as rows of a determinant. -/
theorem rowDet_combine_list (pre suf : List (Fin n → F)) {a : ℕ} (c : List (Fin a → F))
    (hc : c.length = a) (u : Fin a → Fin n → F) :
    rowDet (pre ++ c.map (fun r => ∑ j, r j • u j) ++ suf) =
      rowDet c * rowDet (pre ++ List.ofFn u ++ suf) := by
  obtain ⟨c', rfl⟩ : ∃ c' : Fin a → Fin a → F, c = List.ofFn c' :=
    ⟨fun i => c[(i : ℕ)]'(i.2.trans_eq hc.symm), List.ext_getElem (by simp [hc]) (by simp)⟩
  rw [List.map_ofFn, rowDet_combine pre suf (Matrix.of c') u ((fun r => ∑ j, r j • u j) ∘ c') fun i
      => rfl, rowDet_ofFn _ rfl]
  rfl

/-- The rows of a non-zero determinant span all vectors. -/
theorem span_eq_top_of_rowDet_ne_zero {K : Type*} [Field K] {l : List (Fin n → K)}
    (h : rowDet l ≠ 0) : Submodule.span K {x | x ∈ l} = ⊤ := by
  have hn : l.length = n := by_contra fun hn => h (rowDet_of_length_ne hn)
  obtain ⟨v, rfl⟩ : ∃ v : Fin n → Fin n → K, l = List.ofFn v :=
    ⟨fun i => l[(i : ℕ)]'(i.2.trans_eq hn.symm), List.ext_getElem (by simp [hn]) (by simp)⟩
  rw [rowDet_ofFn _ rfl] at h
  have hli : LinearIndependent K v := Matrix.linearIndependent_rows_of_det_ne_zero h
  rw [← hli.span_eq_top_of_card_eq_finrank' (by simp)]
  congr 1
  ext x
  simp [List.mem_ofFn']

/-- Vectors of the first group of coordinates followed by others: a triangular determinant. -/
theorem rowDet_blocks {a q : ℕ} (π : Fin n ≃ Fin a ⊕ Fin q) (u : List (Fin a → F))
    (v : List (Fin n → F)) (hu : u.length = a) (hv : v.length = q) :
    rowDet (u.map (fun (x : Fin a → F) l => Sum.elim x 0 (π l)) ++ v) =
      ((Equiv.Perm.sign (BasedChainComplex.splitPerm π) : ℤ) : F) * rowDet u *
        rowDet (v.map fun (x : Fin n → F) k => x (π.symm (Sum.inr k))) := by
  have hn : a + q = n := by simpa using (Fintype.card_congr π).symm
  subst hn
  obtain ⟨u', hu'⟩ : ∃ u' : Fin a → Fin a → F, u = List.ofFn u' :=
    ⟨fun i => u[(i : ℕ)]'(i.2.trans_eq hu.symm), List.ext_getElem (by simp [hu]) (by simp)⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Fin q → Fin (a + q) → F, v = List.ofFn v' :=
    ⟨fun i => v[(i : ℕ)]'(i.2.trans_eq hv.symm), List.ext_getElem (by simp [hv]) (by simp)⟩
  conv_lhs => rw [hu', hv', List.map_ofFn, ← List.ofFn_fin_append, rowDet_ofFn _ rfl]
  conv_rhs =>
    rw [hu', hv', List.map_ofFn, rowDet_ofFn _ rfl, rowDet_ofFn _ rfl]
  simp only [Fin.cast_eq_self]
  set σ : Equiv.Perm (Fin (a + q)) := π.trans finSumFinEquiv
  have hM : (Matrix.of fun i => Fin.append ((fun (x : Fin a → F) l => Sum.elim x 0 (π l))
      ∘ u') v' i) =
      ((Matrix.fromBlocks (Matrix.of u') 0
        (Matrix.of fun i l => v' i (π.symm (Sum.inl l)))
        (Matrix.of fun i k => v' i (π.symm (Sum.inr k)))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).submatrix id σ := by
    ext i l
    obtain ⟨l, rfl⟩ := π.symm.surjective l
    cases i using Fin.addCases <;> rcases l with l | l <;> simp [σ]
  rw [hM, Matrix.det_permute', Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
  rw [show BasedChainComplex.splitPerm π = σ by simp [BasedChainComplex.splitPerm, σ]]
  simp [mul_assoc]

end Canon

end

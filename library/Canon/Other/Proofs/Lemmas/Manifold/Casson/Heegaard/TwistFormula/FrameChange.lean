import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# From the frame of a meeting to the coordinates of the two handlebodies

The columns of the frame at a meeting are combinations of the coordinates of pairs of tuples, taken
in the order of the homology matrix: the framings of the two handlebodies after changing the sign
of the second, then the orbit in the first and in both. This change of columns has positive
determinant.

## Main results

* `Canon.CassonHeegaard.det_pairBasis`, `Canon.CassonHeegaard.det_frameColumns`
* `Canon.CassonHeegaard.mul_frameColumns_apply`
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The slots of the surface in the order of their positions. -/
def slotOrder : Fin (2 * g) ≃ Fin g × Fin 2 :=
  (finCongr (mul_comm 2 g)).trans finProdFinEquiv.symm

theorem slotOrder_eq_slot (m : Fin (2 * g)) : slotOrder m = slot m m.isLt := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [slotOrder, slot, finProdFinEquiv]

/-- The generators of the first handlebody, then those of the second, as slots. -/
def sumSlot : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
  finSumFinEquiv.trans ((finCongr (two_mul g).symm).trans slotOrder)

theorem sumSlot_inl (k : Fin g) : sumSlot (Sum.inl k) = slot k (by omega) := by
  simp [sumSlot, slotOrder_eq_slot]

theorem sumSlot_inr (k : Fin g) : sumSlot (Sum.inr k) = slot (g + k) (by omega) := by
  simp [sumSlot, slotOrder_eq_slot, add_comm]

/-- Pairs of framings, read on the slots in the order of the homology matrix. -/
def pairBasis (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  (fromBlocks A 0 0 B).submatrix
    (((sumSlot (g := g)).symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _))
    (((sumSlot (g := g)).symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _))

/-- A pair of framings has the product of their determinants. -/
theorem det_pairBasis (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ) :
    (pairBasis A B).det = A.det * B.det := by
  rw [pairBasis, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- A sum over the slots, split by handlebodies. -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (f : (Fin g × Fin 2) × Fin 3 → M) :
    ∑ x, f x = (∑ p : Fin g × Fin 3, f (slot p.1 (by omega), p.2)) +
      ∑ p : Fin g × Fin 3, f (slot (g + p.1) (by omega), p.2) := by
  rw [Fintype.sum_prod_type, ← sumSlot.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp [sumSlot_inl, sumSlot_inr]

/-- The change of columns from pairs of coordinates to the frame, on slots. -/
def frameColumns : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ :=
  Matrix.of fun r c =>
    let n := 2 * (r.1 : ℕ) + r.2
    let m := 2 * (c.1 : ℕ) + c.2
    if m + 1 < g then (if n = m then 1 else 0)
    else if m + 2 < 2 * g then (if n = m + 1 then -1 else 0)
    else (if n + 1 = g then 1 else 0) + if m + 1 = 2 * g ∧ n + 1 = 2 * g then 1 else 0

/-- The change of columns has determinant one. -/
theorem det_frameColumns : (frameColumns (g := g)).det = 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact det_isEmpty
  have : NeZero (2 * g) := ⟨by omega⟩
  have hv : ∀ m : Fin (2 * g), 2 * ((slotOrder m).1 : ℕ) + (slotOrder m).2 = m := fun m => by
    simp [slotOrder, finProdFinEquiv]; omega
  set a : Fin (2 * g) := ⟨g - 1, by omega⟩
  set b : Fin (2 * g) := ⟨2 * g - 2, by omega⟩
  have hab : a ≤ b := by simp [a, b, Fin.le_def]; omega
  set σ := Fin.cycleIcc a b
  set X := (frameColumns (g := g)).submatrix slotOrder slotOrder with hX
  have hσ : ∀ n : Fin (2 * g), (σ n : ℕ) =
      if g - 1 ≤ (n : ℕ) ∧ (n : ℕ) < 2 * g - 2 then (n : ℕ) + 1
      else if (n : ℕ) = 2 * g - 2 then g - 1 else n := fun n => by
    rcases lt_or_ge n a with h | h
    · rw [Fin.cycleIcc_of_lt h]
      simp [a, Fin.lt_def] at h
      split_ifs <;> omega
    rcases lt_trichotomy n b with h' | rfl | h'
    · rw [Fin.cycleIcc_of_ge_of_lt h h']
      simp [a, b, Fin.lt_def, Fin.le_def] at h h'
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega),
        if_pos ⟨by omega, h'⟩]
    · rw [Fin.cycleIcc_of_last hab]
      simp [a, b]
    · rw [Fin.cycleIcc_of_gt h']
      simp [b, Fin.lt_def] at h'
      split_ifs <;> omega
  have hT : (X.submatrix σ id).det = (-1) ^ (g - 1) := by
    rw [det_of_isUpperTriangular]
    · have hd : ∀ n : Fin (2 * g), X.submatrix σ id n n =
          if g - 1 ≤ (n : ℕ) ∧ (n : ℕ) < 2 * g - 2 then -1 else 1 := fun n => by
        simp only [hX, submatrix_apply, id_eq, frameColumns, Matrix.of_apply, hv, hσ]
        have := n.isLt
        split_ifs <;> first | omega | norm_num
      simp only [hd, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
      congr 1
      rw [← Fin.card_Ico a b |>.trans (show (b : ℕ) - a = g - 1 by simp [a, b]; omega)]
      exact congrArg _ (Finset.ext fun n => by simp [a, b, Fin.le_def, Fin.lt_def]; omega)
    · intro r c hrc
      simp only [id_eq, Fin.lt_def] at hrc
      simp only [hX, submatrix_apply, id_eq, frameColumns, Matrix.of_apply, hv, hσ]
      have := r.isLt
      split_ifs <;> first | omega | norm_num
  rw [det_permute, Fin.sign_cycleIcc_of_le hab, show (b : ℕ) - a = g - 1 by simp [a, b]; omega]
    at hT
  push_cast at hT
  have h1 : ((-1 : ℝ) ^ (g - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hX, det_submatrix_equiv_self] at hT
  exact (mul_eq_left₀ h1).1 hT

/-- The columns of a matrix after the change, by blocks. -/
theorem mul_frameColumns_apply (M : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ)
    (r c : (Fin g × Fin 2) × Fin 3) :
    (M * (frameColumns (g := g) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
        Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) r c =
      if position c + 1 < g then M r c
      else if h : position c + 2 < 2 * g then -M r (slot (position c + 1) (by omega), c.2)
      else M r (slot (g - 1) (by have := position_lt c; omega), c.2) +
        if position c + 1 = 2 * g then M r c else 0 := by
  obtain ⟨j, l⟩ := c
  have hj : 2 * (j.1 : ℕ) + j.2 < 2 * g := position_lt (j, l)
  have hslot : ∀ (x : Fin g × Fin 2) (m : ℕ) (h : m < 2 * g),
      2 * (x.1 : ℕ) + x.2 = m ↔ x = slot m h := fun x m h => by
    simp only [slot, Prod.ext_iff, Fin.ext_iff]
    omega
  have hself : slot (2 * (j.1 : ℕ) + j.2) hj = j := ((hslot j _ hj).1 rfl).symm
  simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Fin g × Fin 2), kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    frameColumns, Matrix.of_apply, position]
  by_cases h1 : 2 * (j.1 : ℕ) + j.2 + 1 < g
  · simp [h1, hslot _ _ hj, hself]
  by_cases h2 : 2 * (j.1 : ℕ) + j.2 + 2 < 2 * g
  · simp [h1, h2, hslot _ _ (show 2 * (j.1 : ℕ) + j.2 + 1 < 2 * g by omega)]
  have e : ∀ x : Fin g × Fin 2, 2 * (x.1 : ℕ) + x.2 + 1 = g ↔ x = slot (g - 1) (by omega) :=
    fun x => by rw [← hslot x (g - 1) (by omega)]; omega
  simp only [if_neg h1, if_neg h2, mul_add, e, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h3 : 2 * (j.1 : ℕ) + j.2 + 1 = 2 * g
  · have e' : ∀ x : Fin g × Fin 2, 2 * (x.1 : ℕ) + x.2 + 1 = 2 * g ↔ x = j := fun x => by
      simp only [Prod.ext_iff, Fin.ext_iff]
      omega
    simp [h3, e', show ¬ 2 * g < g by omega, h2]
  · simp [h1, h2, h3]

end Canon.CassonHeegaard

end

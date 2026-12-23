/-
Sums of simple roots of type B.
-/
import Canon.Hopf.FRT.Classical.Datum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Sums of simple roots of type `B`

* `Published3.TypeB.sum_mul_simpleRoot`: the coordinates of an integral combination of the simple
  roots of type `B_n` in the standard orthonormal basis.
* `Published3.TypeB.sum_sum_mul_simpleRoot`: the combination with given coordinates has their
  partial sums as coefficients.
-/

namespace Published3.TypeB

variable {n : ℕ}

/-- The `l`-th coordinate of the sum of the `x i • α_i` is `x l - x (l - 1)`. -/
theorem sum_mul_simpleRoot (x : Fin n → ℤ) (l : Fin n) :
    ∑ i : Fin n, x i * ClassicalSeries.B.simpleRoot n i l =
      x l - if h : 0 < (l : ℕ) then x ⟨l - 1, by omega⟩ else 0 := by
  have h (i : Fin n) : ClassicalSeries.B.simpleRoot n i l =
      (if l = i then 1 else 0) - (if (l : ℕ) = i + 1 then 1 else 0) := by
    have := i.2
    have := l.2
    simp only [ClassicalSeries.simpleRoot, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  simp only [h, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  split_ifs with h0
  · rw [Finset.sum_eq_single ⟨(l : ℕ) - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]
    · intro b _ hb
      rw [if_neg]
      intro h1
      exact hb (Fin.ext (by simp; omega))
    · simp
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

/-- The element of the root lattice with the coefficients `y 0 + ⋯ + y i` has the coordinates `y`.
-/
theorem sum_sum_mul_simpleRoot (y : Fin n → ℤ) (l : Fin n) :
    ∑ i : Fin n, (∑ j ∈ Finset.Iic i, y j) * ClassicalSeries.B.simpleRoot n i l = y l := by
  rw [sum_mul_simpleRoot]
  split_ifs with h
  · have h1 : Finset.Iic l = insert l (Finset.Iic ⟨(l : ℕ) - 1, by omega⟩) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_insert (by simp [Fin.le_def]; omega), add_sub_cancel_right]
  · have h1 : Finset.Iic l = {l} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_singleton, sub_zero]

/-- The element of the root lattice with the coordinates `y` is determined by them. -/
theorem sum_Iic_sum_mul_simpleRoot (x : Fin n → ℤ) (i : Fin n) :
    ∑ l ∈ Finset.Iic i, ∑ j : Fin n, x j * ClassicalSeries.B.simpleRoot n j l = x i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    have h1 : Finset.Iic (⟨0, hi⟩ : Fin n) = {⟨0, hi⟩} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_singleton, sum_mul_simpleRoot, dif_neg (lt_irrefl 0), sub_zero]
  | succ i ih =>
    have h1 : Finset.Iic (⟨i + 1, hi⟩ : Fin n) =
        insert ⟨i + 1, hi⟩ (Finset.Iic ⟨i, Nat.lt_of_succ_lt hi⟩) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    rw [h1, Finset.sum_insert (by simp [Fin.le_def]), ih, sum_mul_simpleRoot,
      dif_pos (Nat.succ_pos i)]
    exact sub_add_cancel _ _

end Published3.TypeB

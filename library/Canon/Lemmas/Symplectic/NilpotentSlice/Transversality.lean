import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Transversality of block companion matrices to their adjoint orbits

A square matrix with index set `Fin m × ι` is in block companion form if, outside its first block
column, it is the identity on the block superdiagonal and zero elsewhere. For `ι = Fin 2` and
trace zero these matrices form the transverse slice at a nilpotent matrix with two equal Jordan
blocks.

The main results are that, at every matrix `y` of this form, the commutators `[u, y]` and the
matrices supported in the first block column span all matrices, and that the sum is direct at the
nilpotent matrix itself.
-/

open Matrix Finset

namespace Symplectic.NilpotentSlice

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- In block companion form, right multiplication by `y` moves every block column one step to
the right, apart from what it puts into the first one. -/
theorem mul_apply_of_companion {κ : Type*} {y : Matrix (Fin m × ι) (Fin m × ι) R}
    (hy : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (u : Matrix κ (Fin m × ι) R) (p : κ) (j : Fin m) (b : ι) (hj : (j : ℕ) ≠ 0) :
    (u * y) p (j, b) = u p (⟨(j : ℕ) - 1, by omega⟩, b) := by
  rw [mul_apply, Finset.sum_eq_single (⟨(j : ℕ) - 1, by omega⟩, b)]
  · rw [hy _ _ _ _ hj, if_pos ⟨by simp only; omega, rfl⟩, mul_one]
  · rintro ⟨i, a⟩ - hne
    rw [hy _ _ _ _ hj, if_neg, mul_zero]
    rintro ⟨h, rfl⟩
    exact hne (Prod.ext (Fin.ext (by simp only; omega)) rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Transversality.** Modulo matrices supported in the first block column, every matrix is a
commutator with a given block companion matrix `y`. -/
theorem exists_sub_commutator_supported (y : Matrix (Fin m × ι) (Fin m × ι) R)
    (hy : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (z : Matrix (Fin m × ι) (Fin m × ι) R) :
    ∃ u : Matrix (Fin m × ι) (Fin m × ι) R, ∀ p (j : Fin m) b, (j : ℕ) ≠ 0 →
      (z - (u * y - y * u)) p (j, b) = 0 := by
  suffices ∀ (n : ℕ) (z : Matrix (Fin m × ι) (Fin m × ι) R),
      (∀ p (j : Fin m) b, n < j → z p (j, b) = 0) →
      ∃ u : Matrix (Fin m × ι) (Fin m × ι) R, ∀ p (j : Fin m) b, (j : ℕ) ≠ 0 →
        (z - (u * y - y * u)) p (j, b) = 0 from
    this m z fun _ j _ h => absurd j.isLt (by omega)
  intro n
  induction n with
  | zero =>
    intro z hz
    refine ⟨0, fun p j b hj => ?_⟩
    simpa using hz p j b (by omega)
  | succ n ih =>
    intro z hz
    let v : Matrix (Fin m × ι) (Fin m × ι) R := Matrix.of fun p q =>
      if h : (q.1 : ℕ) + 1 < m then z p (⟨q.1 + 1, h⟩, q.2) else 0
    have hv : ∀ p (j : Fin m) b, n < j → v p (j, b) = 0 := by
      intro p j b hj
      simp only [v, of_apply]
      split
      · exact hz _ _ _ (by simp only; omega)
      · rfl
    obtain ⟨u, hu⟩ := ih (y * v) fun p j b hj => by
      rw [mul_apply]
      exact Finset.sum_eq_zero fun q _ => by rw [hv q j b hj, mul_zero]
    refine ⟨v + u, fun p j b hj => ?_⟩
    have h1 := hu p j b hj
    have h2 : (v * y) p (j, b) = z p (j, b) := by
      rw [mul_apply_of_companion hy v p j b hj]
      simp only [v, of_apply]
      rw [dif_pos (by omega)]
      congr 2
      ext
      simp only
      omega
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply] at h1 ⊢
    linear_combination h1 - h2

/-- Transversality within trace-zero matrices. -/
theorem exists_traceless_sub_commutator_supported (y : Matrix (Fin m × ι) (Fin m × ι) R)
    (hy : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (z : Matrix (Fin m × ι) (Fin m × ι) R) (hz : z.trace = 0) :
    ∃ u : Matrix (Fin m × ι) (Fin m × ι) R, (z - (u * y - y * u)).trace = 0 ∧
      ∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → (z - (u * y - y * u)) p (j, b) = 0 := by
  obtain ⟨u, hu⟩ := exists_sub_commutator_supported y hy z
  exact ⟨u, by rw [trace_sub, trace_sub, Matrix.trace_mul_comm u y, hz, sub_self, sub_zero], hu⟩

/-- At the nilpotent block shift, a commutator supported in the first block column is zero, so
the slice and the tangent space of the orbit are complementary there. -/
theorem commutator_eq_zero_of_supported (y : Matrix (Fin m × ι) (Fin m × ι) R)
    (hy : ∀ (i j : Fin m) a b, y (i, a) (j, b) = if (i : ℕ) + 1 = (j : ℕ) ∧ a = b then 1 else 0)
    (u : Matrix (Fin m × ι) (Fin m × ι) R)
    (hu : ∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → (u * y - y * u) p (j, b) = 0) :
    u * y - y * u = 0 := by
  have hyu : ∀ i a (q : Fin m × ι), (y * u) (i, a) q =
      if h : (i : ℕ) + 1 < m then u (⟨i + 1, h⟩, a) q else 0 := by
    intro i a q
    rw [mul_apply]
    split
    next h =>
      rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩, a)]
      · rw [hy, if_pos ⟨rfl, rfl⟩, one_mul]
      · rintro ⟨k, c⟩ - hne
        rw [hy, if_neg, zero_mul]
        rintro ⟨hk, rfl⟩
        exact hne (Prod.ext (Fin.ext hk.symm) rfl)
      · exact fun hm => absurd (Finset.mem_univ _) hm
    next h =>
      refine Finset.sum_eq_zero fun ⟨k, c⟩ _ => ?_
      rw [hy, if_neg, zero_mul]
      rintro ⟨hk, -⟩
      omega
  have hlow : ∀ (d : ℕ) (i j : Fin m) a b, m ≤ (i : ℕ) + d → (j : ℕ) < i →
      u (i, a) (j, b) = 0 := by
    intro d
    induction d with
    | zero => intro i j a b h; omega
    | succ d ih =>
      intro i j a b hd hlt
      have h := hu (i, a) ⟨(j : ℕ) + 1, by omega⟩ b (by simp)
      rw [Matrix.sub_apply, mul_apply_of_companion (fun i j a b _ => hy i j a b) u _ _ _
        (by simp), hyu, sub_eq_zero] at h
      simp only [add_tsub_cancel_right, Fin.eta] at h
      rw [h]
      split
      · exact ih _ _ _ _ (by simp only; omega) (by simp only; omega)
      · rfl
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.zero_apply]
  by_cases hj : (j : ℕ) = 0
  · rw [Matrix.sub_apply, hyu]
    have h0 : (u * y) (i, a) (j, b) = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun ⟨k, c⟩ _ => ?_
      rw [hy, if_neg, mul_zero]
      rintro ⟨hk, -⟩
      omega
    rw [h0, zero_sub, neg_eq_zero]
    split
    · exact hlow m _ _ _ _ (by simp only; omega) (by simp only; omega)
    · rfl
  · exact hu _ j b hj

end Symplectic.NilpotentSlice

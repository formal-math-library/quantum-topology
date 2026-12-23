/-
Cosets of the unitriangular matrices of size two as vectors of the plane.
-/
import Canon.Lemmas.Ptolemy.DecorationCoordinates

/-!
# Cosets of size two

A coset `A N` in `SL(2, ℂ)` is the first column of `A`. Two of them are in general position if the
columns have a nonzero determinant, which is the lower left entry of `A⁻¹ B`; so these entries are
the Ptolemy coordinates of four cosets.

## Main results

* `Supplements.VertexCosets.mk_eq_mk_iff`: equality of cosets.
* `Supplements.VertexCosets.cosetDet_pair`: the Ptolemy coordinates.
* `Supplements.VertexCosets.cosetDet_ne_zero`: general position.
-/

noncomputable section

open Matrix Ptolemy

namespace Supplements.VertexCosets

lemma coe_inv_mul (A B : SpecialLinearGroup (Fin 2) ℂ) :
    ((A⁻¹ * B : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![A 1 1 * B 0 0 - A 0 1 * B 1 0, A 1 1 * B 0 1 - A 0 1 * B 1 1;
        A 0 0 * B 1 0 - A 1 0 * B 0 0, A 0 0 * B 1 1 - A 1 0 * B 0 1] := by
  show A.1.adjugate * B.1 = _
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Two matrices of size two have the same coset if and only if they have the same first column. -/
theorem mk_eq_mk_iff {A B : SpecialLinearGroup (Fin 2) ℂ} :
    (A : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = B ↔
      A 0 0 = B 0 0 ∧ A 1 0 = B 1 0 := by
  have hA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (det_fin_two A.1).symm.trans A.2
  have hB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := (det_fin_two B.1).symm.trans B.2
  rw [QuotientGroup.eq, mem_unipotentSubgroup_iff, coe_inv_mul]
  constructor
  · intro h
    have h0 := h 0 (by norm_num) 0 le_rfl
    have h1 := h 0 (by norm_num) 1 (by norm_num)
    simp at h0 h1
    constructor
    · linear_combination (-A 0 0) * h0 + (-A 0 1) * h1 + B 0 0 * hA
    · linear_combination (-A 1 0) * h0 + (-A 1 1) * h1 + B 1 0 * hA
  · rintro ⟨h0, h1⟩ j hj r hr
    interval_cases j <;> fin_cases r <;> simp at hr ⊢
    · rw [← h0, ← h1]; linear_combination hA
    · rw [← h0, ← h1]; ring
    · rw [h0, h1]; linear_combination hB

variable {q : Fin 4 → SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2}
  {A : Fin 4 → SpecialLinearGroup (Fin 2) ℂ}

/-- The Ptolemy coordinate of four cosets of size two at an edge. -/
theorem cosetDet_pair (hA : ∀ i, (A i : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = q i)
    {i j : Fin 4} (hij : i < j) :
    cosetDet q (Pi.single i 1 + Pi.single j 1) =
      ((A i)⁻¹ * A j : SpecialLinearGroup (Fin 2) ℂ) 1 0 := by
  have hs : ∑ l, (Pi.single i 1 + Pi.single j 1 : Fin 4 → ℕ) l = 2 := by
    simp [Finset.sum_add_distrib]
  rw [← cosetDet_eq (q := q) (A := A) (fun i _ => hA i) hs, ← det_columnsMatrix _ hs, coe_inv_mul,
    show columnsMatrix (fun l => (A l).1) _ hs =
      !![(A i).1 0 0, (A j).1 0 0; (A i).1 1 0, (A j).1 1 0] from ?_]
  · rw [det_fin_two_of]
    simp
    ring
  · ext r k
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (fin_cases r <;> fin_cases k <;> rfl)

lemma eq_single_or_pair {p : Fin 4 → ℕ} (hp : ∑ i, p i = 2) :
    (∃ i, p = Pi.single i 2) ∨ ∃ i j, i < j ∧ p = Pi.single i 1 + Pi.single j 1 := by
  have key : ∀ a b c d : Fin 3, (a : ℕ) + b + c + d = 2 →
      (∃ i : Fin 4, ![(a : ℕ), b, c, d] = Pi.single i 2) ∨
        ∃ i j : Fin 4, i < j ∧ ![(a : ℕ), b, c, d] = Pi.single i 1 + Pi.single j 1 := by
    decide
  have hle : ∀ i, p i < 3 := fun i => Nat.lt_succ_of_le
    (hp ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have e : p = ![p 0, p 1, p 2, p 3] := by ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four] at hp
  rw [e]
  exact key ⟨_, hle 0⟩ ⟨_, hle 1⟩ ⟨_, hle 2⟩ ⟨_, hle 3⟩ hp

/-- Four cosets of size two are in general position if any two of them are. -/
theorem cosetDet_ne_zero
    (hA : ∀ i, (A i : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = q i)
    (h : ∀ i j, i < j → ((A i)⁻¹ * A j : SpecialLinearGroup (Fin 2) ℂ) 1 0 ≠ 0) {p : Fin 4 → ℕ}
    (hp : ∑ i, p i = 2) : cosetDet q p ≠ 0 := by
  obtain ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ := eq_single_or_pair hp
  · rw [cosetDet_single]
    exact one_ne_zero
  · rw [cosetDet_pair hA hij]
    exact h i j hij

end Supplements.VertexCosets

end

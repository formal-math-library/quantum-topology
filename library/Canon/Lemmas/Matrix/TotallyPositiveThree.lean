/-
Totally positive upper unitriangular `3 × 3` matrices.
-/
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Tactic

/-!
# Totally positive upper unitriangular `3 × 3` matrices

An upper unitriangular real `3 × 3` matrix `(1 a b; 0 1 c; 0 0 1)` is totally positive, in the
sense of the minors that do not vanish identically on upper triangular matrices
(`Matrix.IsTotallyPositiveUpperTriangular`), exactly when `a, b, c > 0` and `b < a c`: the minors
in question are `1`, the entries `a`, `b`, `c` and `a c - b`.
-/

open Matrix

namespace Matrix

/-- The three elements of `Fin 3`. -/
private theorem fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- A strictly monotone map `Fin k → Fin 3` has `k ≤ 3`. -/
private theorem le_three_of_strictMono {k : ℕ} {r : Fin k → Fin 3} (hr : StrictMono r) : k ≤ 3 := by
  simpa using Fintype.card_le_of_injective r hr.injective

/-- The strictly monotone maps `Fin 2 → Fin 3`: the three pairs `i < j`. -/
private theorem strictMono_fin_two_fin_three {r : Fin 2 → Fin 3} (hr : StrictMono r) :
    (r 0 = 0 ∧ r 1 = 1) ∨ (r 0 = 0 ∧ r 1 = 2) ∨ (r 0 = 1 ∧ r 1 = 2) := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  have : ((r 0).val = 0 ∧ (r 1).val = 1) ∨ ((r 0).val = 0 ∧ (r 1).val = 2) ∨
      ((r 0).val = 1 ∧ (r 1).val = 2) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
  · exact Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩)

/-- The only strictly monotone map `Fin 3 → Fin 3` is the identity. -/
private theorem strictMono_fin_three {r : Fin 3 → Fin 3} (hr : StrictMono r) :
    r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 2 := by
  have h2 := (r 2).isLt
  have h01 : (r 0).val < (r 1).val := hr (show (0 : Fin 3) < 1 by decide)
  have h12 : (r 1).val < (r 2).val := hr (show (1 : Fin 3) < 2 by decide)
  exact ⟨Fin.ext (by show (r 0).val = 0; omega), Fin.ext (by show (r 1).val = 1; omega),
    Fin.ext (by show (r 2).val = 2; omega)⟩

/-- An upper unitriangular real `3 × 3` matrix is totally positive exactly when its entries above
the diagonal are positive and the minor `A₀₁ A₁₂ - A₀₂` of the rows `0, 1` and the columns `1, 2`
is positive. -/
theorem isTotallyPositiveUpperTriangular_fin_three_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hd : ∀ i, A i i = 1) (hl : ∀ i j, j < i → A i j = 0) :
    A.IsTotallyPositiveUpperTriangular ↔
      0 < A 0 1 ∧ 0 < A 1 2 ∧ 0 < A 0 2 ∧ A 0 2 < A 0 1 * A 1 2 := by
  have a00 := hd 0
  have a11 := hd 1
  have a22 := hd 2
  have a10 := hl 1 0 (by decide)
  have a20 := hl 2 0 (by decide)
  have a21 := hl 2 1 (by decide)
  constructor
  · intro hA
    have hU : (!![1, 1, 1; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).IsUpperTriangular := by
      intro a b hab
      rcases fin_three_eq a with rfl | rfl | rfl <;> rcases fin_three_eq b with rfl | rfl | rfl <;>
        first | rfl | exact absurd hab (by decide)
    have entry : ∀ i j : Fin 3, (!![1, 1, 1; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) i j ≠ 0 →
        0 < A i j := fun i j hij => by
      have h := hA.2 1 (fun _ => i) (fun _ => j) (Subsingleton.strictMono _)
        (Subsingleton.strictMono _) ⟨_, hU, by rw [det_unique]; exact hij⟩
      rwa [det_unique] at h
    refine ⟨entry 0 1 (by simp), entry 1 2 (by simp), entry 0 2 (by simp), ?_⟩
    have hV : (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).IsUpperTriangular := by
      intro a b hab
      rcases fin_three_eq a with rfl | rfl | rfl <;> rcases fin_three_eq b with rfl | rfl | rfl <;>
        first | rfl | exact absurd hab (by decide)
    have hr : StrictMono (![0, 1] : Fin 2 → Fin 3) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
    have hc : StrictMono (![1, 2] : Fin 2 → Fin 3) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
    have h := hA.2 2 ![0, 1] ![1, 2] hr hc ⟨_, hV, by rw [det_fin_two]; simp⟩
    rw [det_fin_two] at h
    simp only [submatrix_apply, cons_val_zero, cons_val_one] at h
    rw [a11, mul_one] at h
    linarith
  · rintro ⟨h01, h12, h02, hlt⟩
    refine ⟨fun i j hij => hl i j hij, fun k r c hr hc hB => ?_⟩
    obtain ⟨B, hBt, hBd⟩ := hB
    have b10 : B 1 0 = 0 := hBt (show id (0 : Fin 3) < id 1 by decide)
    have b20 : B 2 0 = 0 := hBt (show id (0 : Fin 3) < id 2 by decide)
    have b21 : B 2 1 = 0 := hBt (show id (1 : Fin 3) < id 2 by decide)
    have hk := le_three_of_strictMono hr
    interval_cases k
    · rw [det_isEmpty]
      exact one_pos
    · rw [det_unique] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r default = i at hBd ⊢
      generalize c default = j at hBd ⊢
      rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_three_eq j with rfl | rfl | rfl
      · rw [a00]; exact one_pos
      · exact h01
      · exact h02
      · exact absurd b10 hBd
      · rw [a11]; exact one_pos
      · exact h12
      · exact absurd b20 hBd
      · exact absurd b21 hBd
      · rw [a22]; exact one_pos
    · rw [det_fin_two] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      rcases strictMono_fin_two_fin_three hr with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
        rcases strictMono_fin_two_fin_three hc with ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ <;>
        rw [e0, e1, f0, f1] at hBd ⊢
      · rw [a00, a11, a10]; norm_num
      · rw [a00, a10]; linarith
      · rw [a11]; linarith
      · exact absurd (by rw [b21, b20]; ring) hBd
      · rw [a00, a22, a20]; norm_num
      · rw [a22, a21]; linarith
      · exact absurd (by rw [b10, b20]; ring) hBd
      · exact absurd (by rw [b10, b20]; ring) hBd
      · rw [a11, a22, a21]; norm_num
    · obtain ⟨e0, e1, e2⟩ := strictMono_fin_three hr
      obtain ⟨f0, f1, f2⟩ := strictMono_fin_three hc
      rw [det_fin_three]
      simp only [submatrix_apply, e0, e1, e2, f0, f1, f2, a00, a11, a22, a10, a20, a21]
      norm_num

namespace SpecialLinearGroup

/-- The totally positive part of the upper unitriangular subgroup of `SL₃(ℝ)`: the matrices
`(1 a b; 0 1 c; 0 0 1)` with `a, b, c > 0` and `b < a c`. -/
theorem mem_positiveUpperUnipotent_fin_three_iff (A : SpecialLinearGroup (Fin 3) ℝ) :
    A ∈ positiveUpperUnipotent ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ b < a * c ∧ A.1 = !![1, a, b; 0, 1, c; 0, 0, 1] := by
  constructor
  · rintro ⟨hd, hP⟩
    have hl : ∀ i j, j < i → A.1 i j = 0 := fun i j hij => hP.1 hij
    obtain ⟨h01, h12, h02, hlt⟩ := (isTotallyPositiveUpperTriangular_fin_three_iff hd hl).1 hP
    refine ⟨A.1 0 1, A.1 0 2, A.1 1 2, h01, h02, h12, hlt, ?_⟩
    ext i j
    rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_three_eq j with rfl | rfl | rfl
    · exact hd 0
    · rfl
    · rfl
    · exact hl 1 0 (by decide)
    · exact hd 1
    · rfl
    · exact hl 2 0 (by decide)
    · exact hl 2 1 (by decide)
    · exact hd 2
  · rintro ⟨a, b, c, ha, hb, hc, hlt, hA⟩
    have hd : ∀ i, A.1 i i = 1 := fun i => by
      rw [hA]
      rcases fin_three_eq i with rfl | rfl | rfl <;> rfl
    have hl : ∀ i j, j < i → A.1 i j = 0 := fun i j hij => by
      rw [hA]
      rcases fin_three_eq i with rfl | rfl | rfl <;> rcases fin_three_eq j with rfl | rfl | rfl <;>
        first | rfl | exact absurd hij (by decide)
    refine ⟨hd, (isTotallyPositiveUpperTriangular_fin_three_iff hd hl).2 ?_⟩
    rw [hA]
    exact ⟨ha, hc, hb, hlt⟩

end SpecialLinearGroup

end Matrix

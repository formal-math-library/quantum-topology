/-
Drinfeld's form sees the weights, not only the lengths, of the monomials.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.Hadic.Exp
import Mathlib.Algebra.Algebra.Rat

/-!
# Weights in Drinfeld's form

* `QuantumGroup.UhB.not_hasDrinfeldForm_unequal_weights`: in type `A₂` the element
  `D (1 + E_0 ⊗̂ F_1)`, whose term has monomials of the same length and of different weights, has
  not Drinfeld's form.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker CartanDatum

/-- A product of `E_i` along `v` moves a basis vector of the vector representation by
`v.length` places, and at one place only by the index of the place. -/
theorem vectorRepA2_E_word (v : List (Fin 2)) (a b : Fin 3)
    (h : vectorRepA2 ℚ 1 (v.map (E ℚ (typeA 2) 1)).prod a b ≠ 0) :
    (b : ℕ) = a + v.length ∧ ((b : ℕ) = a + 1 → ∀ i ∈ v, (i : ℕ) = a) := by
  induction v generalizing a with
  | nil =>
    simp [Matrix.one_apply] at h
    simp [h]
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hlen, -⟩ := ih c (right_ne_zero_of_mul hc)
    have hE : vectorRepA2 ℚ 1 (E ℚ (typeA 2) 1 i) = Matrix.single i.castSucc i.succ 1 := by
      fin_cases i
      · exact vectorRepA2_E_zero ℚ 1
      · exact vectorRepA2_E_one ℚ 1
    have hci : (i : ℕ) = a ∧ (c : ℕ) = a + 1 := by
      have hs := left_ne_zero_of_mul hc
      rw [hE, Matrix.single_apply] at hs
      split_ifs at hs with hac
      · simp [← hac.1, ← hac.2]
      · exact absurd rfl hs
    refine ⟨by simp; omega, fun hb j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hci.1
    · rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0)] at hj
      simp at hj

/-- The same for the products of `F_i`, in the other direction. -/
theorem vectorRepA2_F_word (v : List (Fin 2)) (a b : Fin 3)
    (h : vectorRepA2 ℚ 1 (v.map (F ℚ (typeA 2) 1)).prod a b ≠ 0) :
    (a : ℕ) = b + v.length ∧ ((a : ℕ) = b + 1 → ∀ i ∈ v, (i : ℕ) = b) := by
  induction v generalizing a with
  | nil =>
    simp [Matrix.one_apply] at h
    simp [h]
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hlen, -⟩ := ih c (right_ne_zero_of_mul hc)
    have hF : vectorRepA2 ℚ 1 (F ℚ (typeA 2) 1 i) = Matrix.single i.succ i.castSucc 1 := by
      fin_cases i
      · exact vectorRepA2_F_zero ℚ 1
      · exact vectorRepA2_F_one ℚ 1
    have hci : (a : ℕ) = i + 1 ∧ (c : ℕ) = i := by
      have hs := left_ne_zero_of_mul hc
      rw [hF, Matrix.single_apply] at hs
      split_ifs at hs with hac
      · simp [← hac.1, ← hac.2]
      · exact absurd rfl hs
    refine ⟨by simp; omega, fun hb j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · rw [List.eq_nil_of_length_eq_zero (by omega : v.length = 0)] at hj
      simp at hj

/-- **Equal lengths are not enough.** In type `A₂` the element `D (1 + E_0 ⊗̂ F_1)` has not
Drinfeld's form. -/
theorem not_hasDrinfeldForm_unequal_weights (hC : (typeA 2).IsFiniteType) :
    ¬ HasDrinfeldForm ℚ (typeA 2) 1 hC
      (((diagonalPart ℚ (typeA 2) 1 hC :
          (Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1))ˣ) :
          Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1)) *
        (1 + Hadic.tmul ℚ (E ℚ (typeA 2) 1 0) (F ℚ (typeA 2) 1 1))) := by
  rintro ⟨Θ, hΘ, h⟩
  rw [(diagonalPart ℚ (typeA 2) 1 hC).isUnit.mul_right_inj] at h
  rw [← h, add_sub_cancel_left] at hΘ
  obtain ⟨Φ, hΦ'⟩ : ∃ Φ, Φ =
      Hadic.tensorRep ℚ (vectorRepA2 ℚ 1) (vectorRepA2 ℚ 1) := ⟨_, rfl⟩
  have hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = vectorRepA2 ℚ 1 a ⊗ₖ vectorRepA2 ℚ 1 b :=
    hΦ' ▸ Hadic.tensorRep_tmul ℚ _ _
  have hspan : ∀ x ∈ Submodule.span ℚ⟦X⟧ {x | ∃ v w : List (Fin 2), v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul ℚ (v.map (E ℚ (typeA 2) 1)).prod (w.map (F ℚ (typeA 2) 1)).prod},
      Φ x (0, 2) (1, 1) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, w, hv, hvw, rfl⟩ := hx
      rw [hΦ, Matrix.kronecker_apply]
      by_contra hne
      obtain ⟨hv1, hv0⟩ := vectorRepA2_E_word v 0 1 (left_ne_zero_of_mul hne)
      obtain ⟨hw1, hw0⟩ := vectorRepA2_F_word w 2 1 (right_ne_zero_of_mul hne)
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil v hv
      have hi0 := hv0 (by simp) i hi
      have hi1 := hw0 (by simp) i (hvw.mem_iff.1 hi)
      simp [hi0] at hi1
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  obtain ⟨u, hu, y, hy⟩ := hΘ 1
  have h1 := congrFun (congrFun (congrArg Φ (sub_eq_iff_eq_add.mp hy)) (0, 2)) (1, 1)
  rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, hspan u hu, add_zero, hΦ,
    Matrix.kronecker_apply, vectorRepA2_E_zero, vectorRepA2_F_one, Matrix.single_apply_same,
    Matrix.single_apply_same] at h1
  have h2 := congrArg constantCoeff h1
  simp at h2

end UhB

end QuantumGroup

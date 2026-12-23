/-
A negative definite framed link as a sequence of negative surgeries on single components.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.SchurSquare
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The steps of a negative definite surgery

Let `M` be the rational linking matrix of an ordered framed link.  Surgery on the first `k`
components has the leading block `A` of size `k` as matrix, and the next component, which links
them by `b`, has there the rational framing `M k k - b A⁻¹ b` and sees a covector `c` as
`c k - b A⁻¹ c`.  For a negative definite `M` all these framings are negative and `c² + n` is the
sum of the values `w² / f + 1` of the steps.

## Main results

* `Matrix.step_framing_neg`: the framing of every step is negative.
* `Matrix.det_step`: it is the ratio of successive leading minors.
* `Matrix.sum_steps_eq`: `c² + n` is the sum over the steps.
-/

namespace Matrix

/-- A negative definite matrix is symmetric. -/
theorem isSymm_of_negDef {m : Type*} {M : Matrix m m ℚ} (hM : (-M).PosDef) : M.IsSymm := by
  have := hM.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at this

section Last

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}

/-- A symmetric matrix with the last row and column split off. -/
theorem submatrix_finSumFinEquiv (hM : M.IsSymm) :
    M.submatrix (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
        (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) =
      fromBlocks (M.submatrix Fin.castSucc Fin.castSucc)
        (replicateCol (Fin 1) fun i : Fin n => M i.castSucc (Fin.last n))
        (replicateCol (Fin 1) fun i : Fin n => M i.castSucc (Fin.last n))ᵀ
        (of fun _ _ => M (Fin.last n) (Fin.last n)) := by
  have hl : ∀ j : Fin 1, Fin.natAdd n j = Fin.last n := fun j =>
    Fin.ext (by simp [Fin.fin_one_eq_zero j])
  ext (i | i) (j | j) <;>
    simp [hl, Fin.castSucc, replicateCol_apply, hM.apply]

/-- The framing of the last component in the surgery on the others. -/
theorem schur_last_apply :
    ((of fun _ _ : Fin 1 => M (Fin.last n) (Fin.last n)) -
        (replicateCol (Fin 1) fun i : Fin n => M i.castSucc (Fin.last n))ᵀ *
          (M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *
          replicateCol (Fin 1) fun i : Fin n => M i.castSucc (Fin.last n)) (0 : Fin 1) (0 : Fin 1) =
      M (Fin.last n) (Fin.last n) - (fun i : Fin n => M i.castSucc (Fin.last n)) ⬝ᵥ
        (M.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
          fun i : Fin n => M i.castSucc (Fin.last n) := by
  simp only [sub_apply, of_apply, Matrix.mul_assoc]
  rfl

variable (hM : (-M).PosDef)
include hM

/-- The last step: its framing is negative, it is the ratio of the two determinants, and it
contributes `w² / f + 1` to the square plus the rank. -/
theorem last_step (c : Fin (n + 1) → ℚ) :
    let A := M.submatrix Fin.castSucc Fin.castSucc
    let b := fun i : Fin n => M i.castSucc (Fin.last n)
    let f := M (Fin.last n) (Fin.last n) - b ⬝ᵥ A⁻¹ *ᵥ b
    (-A).PosDef ∧ f < 0 ∧ M.det = A.det * f ∧
      c ⬝ᵥ M⁻¹ *ᵥ c + (n + 1 : ℕ) =
        ((fun i => c i.castSucc) ⬝ᵥ A⁻¹ *ᵥ (fun i => c i.castSucc) + n) +
          ((c (Fin.last n) - b ⬝ᵥ A⁻¹ *ᵥ fun i => c i.castSucc) ^ 2 / f + 1) := by
  intro A b f
  have hA' : ∀ x : Fin n, x.castSucc = Fin.castAdd 1 x := fun _ => rfl
  set e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  set B := replicateCol (Fin 1) b
  set D : Matrix (Fin 1) (Fin 1) ℚ := of fun _ _ => M (Fin.last n) (Fin.last n)
  have he : M.submatrix e e = fromBlocks A B Bᵀ D := submatrix_finSumFinEquiv (isSymm_of_negDef hM)
  have hB : (-fromBlocks A B Bᵀ D).PosDef := by
    rw [← he, show -(M.submatrix e e) = (-M).submatrix e e from rfl]
    exact hM.submatrix e.injective
  obtain ⟨hA, hS⟩ := negDef_fromBlocks hB
  have hf : (D - Bᵀ * A⁻¹ * B) 0 0 = f := schur_last_apply
  have hS0 : f < 0 := by
    have h := hS.diag_pos (i := (0 : Fin 1))
    rw [neg_apply, hf] at h
    linarith
  refine ⟨hA, hS0, ?_, ?_⟩
  · let _ := A.invertibleOfIsUnitDet (isUnit_det_of_negDef hA)
    rw [← det_submatrix_equiv_self e M, he, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one, hf]
  · have hc : c ∘ e = Sum.elim (fun i => c i.castSucc) fun _ : Fin 1 => c (Fin.last n) := by
      funext i
      rcases i with i | i
      · simp [e, hA']
      · simp only [e, Function.comp_apply, finSumFinEquiv_apply_right, Sum.elim_inr]
        exact congrArg c (Fin.ext (by simp [Fin.fin_one_eq_zero i]))
    have hq : c ⬝ᵥ M⁻¹ *ᵥ c = (c ∘ e) ⬝ᵥ (M.submatrix e e)⁻¹ *ᵥ (c ∘ e) := by
      rw [inv_submatrix_equiv, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm,
        Function.comp_id, comp_equiv_dotProduct_comp_equiv]
    have hcard : ((n + 1 : ℕ) : ℚ) = Fintype.card (Fin n ⊕ Fin 1) := by simp
    rw [hq, he, hc, hcard, dotProduct_inv_mulVec_add_card_fromBlocks hB, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_one]
    congr 2
    rw [show ((D - Bᵀ * A⁻¹ * B)⁻¹) = of fun _ _ => f⁻¹ by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, inv_def, adjugate_subsingleton,
        det_fin_one, hf]
      simp]
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.sub_apply, of_apply]
    rw [show ∑ x, Bᵀ 0 x * ∑ x_1, A⁻¹ x x_1 * c x_1.castSucc =
      ∑ x, b x * ∑ x_1, A⁻¹ x x_1 * c x_1.castSucc from rfl]
    field_simp

end Last

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (hM : (-M).PosDef)
include hM

/-- In a negative definite surgery every component has a negative rational framing in the surgery
on the preceding ones. -/
theorem step_framing_neg (k : Fin n) :
    M k k - (fun i : Fin k => M (Fin.castLE k.2.le i) k) ⬝ᵥ
      (M.submatrix (Fin.castLE k.2.le) (Fin.castLE k.2.le))⁻¹ *ᵥ
        (fun i : Fin k => M (Fin.castLE k.2.le i) k) < 0 :=
  (last_step (hM.submatrix (Fin.castLE_injective (show (k : ℕ) + 1 ≤ n from k.2))) 0).2.1

/-- The framing of a step is the ratio of successive leading minors. -/
theorem det_step (k : Fin n) :
    (M.submatrix (Fin.castLE (show (k : ℕ) + 1 ≤ n from k.2))
        (Fin.castLE (show (k : ℕ) + 1 ≤ n from k.2))).det =
      (M.submatrix (Fin.castLE k.2.le) (Fin.castLE k.2.le)).det *
        (M k k - (fun i : Fin k => M (Fin.castLE k.2.le i) k) ⬝ᵥ
          (M.submatrix (Fin.castLE k.2.le) (Fin.castLE k.2.le))⁻¹ *ᵥ
            fun i : Fin k => M (Fin.castLE k.2.le i) k) :=
  (last_step (hM.submatrix (Fin.castLE_injective (show (k : ℕ) + 1 ≤ n from k.2))) 0).2.2.1

/-- The square plus the rank of a covector is the sum over the steps. -/
theorem sum_steps_eq (c : Fin n → ℚ) :
    c ⬝ᵥ M⁻¹ *ᵥ c + n =
      ∑ k : Fin n, ((c k - (fun i : Fin k => M (Fin.castLE k.2.le i) k) ⬝ᵥ
          (M.submatrix (Fin.castLE k.2.le) (Fin.castLE k.2.le))⁻¹ *ᵥ
            fun i : Fin k => c (Fin.castLE k.2.le i)) ^ 2 /
        (M k k - (fun i : Fin k => M (Fin.castLE k.2.le i) k) ⬝ᵥ
          (M.submatrix (Fin.castLE k.2.le) (Fin.castLE k.2.le))⁻¹ *ᵥ
            fun i : Fin k => M (Fin.castLE k.2.le i) k) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hA, -, -, hq⟩ := last_step hM c
    rw [hq, ih hA, Fin.sum_univ_castSucc]
    rfl

end Matrix

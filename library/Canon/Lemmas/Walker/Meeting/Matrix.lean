/-
The determinant of the linearised equation at a common point of two families of tuples of SU(2).
-/
import Canon.Lemmas.Casson.Sign.Orientation
import Mathlib.GroupTheory.Perm.Fin

/-!
# The matrix of the linearised equation at a meeting

Two handlebodies of genus `g` have `g` letters each, their surface has `2 g`.  At a common point of
two families of tuples of the surface, one for each handlebody, let `D₁`, `D₂` be the differentials
of the families and `K₁`, `K₂` the directions of conjugation on the two sides, so that
`D₁ * K₁ = D₂ * K₂`.  With three normals `N` and three conditions `P₁`, `P₂` one has the square
matrix with the rows `D₁, D₂, N` and `P₁, -P₂, 0`.  Its determinant is, up to factors that are the
determinants of frames, that of the frame of `D₁`, `D₂`, the directions of conjugation and `N`.

## Main definitions and results

* `ComparisonTheorems.Walker.meetingMatrix D₁ D₂ N P₁ P₂`: the matrix.  Its columns list the letters of
  the first handlebody, then those of the second, in the order of the letters of the surface.
* `ComparisonTheorems.Walker.det_meetingMatrix`: its determinant.
-/

open Matrix Casson.HeegaardSign

namespace ComparisonTheorems.Walker

variable {g k n : ℕ}

/-! ### The order of the columns -/

/-- The letters of the two handlebodies, one after the other, in the order of those of the
surface. -/
def sides (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
  (finSumFinEquiv.trans (finCongr (mul_two g).symm)).trans finProdFinEquiv.symm

/-- The place of a letter of a handlebody. -/
theorem val_sides (s : Fin g ⊕ Fin g) :
    ((sides g s).2 : ℕ) + 2 * (sides g s).1 = finSumFinEquiv s :=
  congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)

/-- The slots of the two handlebodies, one after the other, in the order of those of the surface. -/
def sideSlots (g : ℕ) : (Fin g × Fin 3) ⊕ (Fin g × Fin 3) ≃ Slot g :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((sides g).prodCongr (Equiv.refl _))

/-- The slots of a handlebody, with the last three set apart. -/
def lastThree (hk : k + 3 = 3 * g) : Fin k ⊕ Fin 3 ≃ Fin g × Fin 3 :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finProdFinEquiv.symm

/-- The place of a slot of a handlebody. -/
theorem val_lastThree (hk : k + 3 = 3 * g) (s : Fin k ⊕ Fin 3) :
    ((lastThree hk s).2 : ℕ) + 3 * (lastThree hk s).1 = finSumFinEquiv s :=
  congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)

/-- The place of a slot of the first handlebody. -/
theorem position_sideSlots_inl (hk : k + 3 = 3 * g) (s : Fin k ⊕ Fin 3) :
    position (sideSlots g (Sum.inl (lastThree hk s))) = finSumFinEquiv s := by
  have h := val_sides (Sum.inl (lastThree hk s).1)
  have h' := val_lastThree hk s
  simp [sideSlots, position] at h h' ⊢
  omega

/-- The place of a slot of the second handlebody. -/
theorem position_sideSlots_inr (hk : k + 3 = 3 * g) (s : Fin k ⊕ Fin 3) :
    position (sideSlots g (Sum.inr (lastThree hk s))) = 3 * g + finSumFinEquiv s := by
  have h := val_sides (Sum.inr (lastThree hk s).1)
  have h' := val_lastThree hk s
  simp [sideSlots, position] at h h' ⊢
  omega

/-- The columns of the matrix: those of each handlebody, with the directions of conjugation last,
and the normals. -/
def meetingColumns (hk : k + 3 = 3 * g) :
    ((Fin k ⊕ Fin 3) ⊕ (Fin k ⊕ Fin 3)) ⊕ Fin 3 ≃ Slot g ⊕ Fin 3 :=
  (((lastThree hk).sumCongr (lastThree hk)).trans (sideSlots g)).sumCongr (Equiv.refl _)

/-- The columns of a frame of the tuples of the surface, and three more. -/
def frameFirst (hn : n + 6 = 6 * g) (hk : k + k = n) :
    ((Fin k ⊕ Fin k) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 3 ≃ Slot g ⊕ Fin 3 :=
  (((finSumFinEquiv.trans (finCongr hk)).sumCongr (Equiv.refl _)).trans
    (frameColumns hn)).sumCongr (Equiv.refl _)

/-- The columns of a frame among those of the matrix; the three more are the directions of
conjugation of the first handlebody. -/
def regroupSides (k : ℕ) : ((Fin k ⊕ Fin k) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 3 ≃
    ((Fin k ⊕ Fin 3) ⊕ (Fin k ⊕ Fin 3)) ⊕ Fin 3 where
  toFun
    | Sum.inl (Sum.inl (Sum.inl v)) => Sum.inl (Sum.inl (Sum.inl v))
    | Sum.inl (Sum.inl (Sum.inr v)) => Sum.inl (Sum.inr (Sum.inl v))
    | Sum.inl (Sum.inr (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inr l))
    | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr l
    | Sum.inr l => Sum.inl (Sum.inl (Sum.inr l))
  invFun
    | Sum.inl (Sum.inl (Sum.inl v)) => Sum.inl (Sum.inl (Sum.inl v))
    | Sum.inl (Sum.inr (Sum.inl v)) => Sum.inl (Sum.inl (Sum.inr v))
    | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inl (Sum.inr (Sum.inl l))
    | Sum.inr l => Sum.inl (Sum.inr (Sum.inr l))
    | Sum.inl (Sum.inl (Sum.inr l)) => Sum.inr l
  left_inv := by rintro (((v | v) | (l | l)) | l) <;> rfl
  right_inv := by rintro (((v | l) | (v | l)) | l) <;> rfl

/-- The list of the columns. -/
def columnOrder (g : ℕ) : Slot g ⊕ Fin 3 ≃ Fin (g * 2 * 3 + 3) :=
  ((slotOrder g).symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- The place of a column of a handlebody. -/
theorem val_columnOrder_inl (p : Slot g) : (columnOrder g (Sum.inl p) : ℕ) = position p := by
  simp [columnOrder, val_slotOrder_symm]

/-- The place of one of the last three columns. -/
theorem val_columnOrder_inr (l : Fin 3) : (columnOrder g (Sum.inr l) : ℕ) = 6 * g + l := by
  simp [columnOrder]
  omega

/-- The values of a cycle that ends at the last place. -/
theorem val_cycleIcc_last {m : ℕ} (i j : Fin (m + 1)) :
    (Fin.cycleIcc i (Fin.last m) j : ℕ) =
      if (j : ℕ) < i then (j : ℕ) else if (j : ℕ) = m then (i : ℕ) else j + 1 := by
  split_ifs with h1 h2
  · rw [Fin.cycleIcc_of_lt (Fin.lt_def.2 h1)]
  · rw [show j = Fin.last m from Fin.ext h2, Fin.cycleIcc_of_last (Fin.le_last _)]
  · have hj : j < Fin.last m := Fin.lt_def.2 (by rw [Fin.val_last]; omega)
    rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.2 (by omega)) hj, Fin.val_add_one_of_lt hj]

/-- The sign of the change of order: three columns move to the end. -/
theorem sign_regroupSides (hn : n + 6 = 6 * g) (hkn : k + k = n) (hk : k + 3 = 3 * g) :
    Equiv.Perm.sign ((frameFirst hn hkn).symm.trans
      ((regroupSides k).trans (meetingColumns hk))) = (-1) ^ (g + 1) := by
  set c := Fin.cycleIcc (⟨k, by omega⟩ : Fin (g * 2 * 3 + 2 + 1)) (Fin.last _) with hc
  have h3 : ∀ j : Fin (g * 2 * 3 + 2 + 1), ((c ^ 3) j : ℕ) =
      if (j : ℕ) < k then (j : ℕ) else if (j : ℕ) < g * 2 * 3 then j + 3 else
        j + k - g * 2 * 3 := by
    intro j
    rw [show (c ^ 3) j = c (c (c j)) from rfl]
    simp only [hc, val_cycleIcc_last]
    split_ifs <;> omega
  have key : ∀ q, columnOrder g (((frameFirst hn hkn).symm.trans
      ((regroupSides k).trans (meetingColumns hk))) q) = (c ^ 3) (columnOrder g q) := by
    intro q
    obtain ⟨s, rfl⟩ := (frameFirst hn hkn).surjective q
    refine Fin.ext (Eq.trans ?_ (h3 _).symm)
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases s with ((v | v) | (l | l)) | l <;>
      simp [frameFirst, regroupSides, meetingColumns, val_columnOrder_inl, val_columnOrder_inr,
        position_sideSlots_inl, position_sideSlots_inr, position_frameColumns_inl,
        position_frameColumns_inr_inl, position_frameColumns_inr_inr] <;>
      split_ifs <;> omega
  rw [Equiv.Perm.sign_eq_sign_of_equiv _ (c ^ 3) (columnOrder g) key, map_pow,
    Fin.sign_cycleIcc_of_le (Fin.le_last _), ← pow_mul,
    show ((Fin.last (g * 2 * 3 + 2) : ℕ) - k) * 3 = 2 * (4 * g + 7) + (g + 1) by
      rw [Fin.val_last]; omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### The matrix -/

/-- The matrix of the linearised equation at a meeting, with the rows `D₁, D₂, N` and
`P₁, -P₂, 0`. -/
def meetingMatrix (D₁ D₂ : Matrix (Slot g) (Fin g × Fin 3) ℝ) (N : Matrix (Slot g) (Fin 3) ℝ)
    (P₁ P₂ : Matrix (Fin 3) (Fin g × Fin 3) ℝ) : Matrix (Slot g ⊕ Fin 3) (Slot g ⊕ Fin 3) ℝ :=
  (fromBlocks (fromCols D₁ D₂) N (fromCols P₁ (-P₂)) 0).submatrix id
    ((sideSlots g).sumCongr (Equiv.refl _)).symm

/-- The determinant of the matrix at a meeting, in terms of vectors `V₁`, `V₂` that complete the
directions of conjugation `K₁`, `K₂` to frames of the two handlebodies. -/
theorem det_meetingMatrix (hn : n + 6 = 6 * g) (hkn : k + k = n) (hk : k + 3 = 3 * g)
    {D₁ D₂ : Matrix (Slot g) (Fin g × Fin 3) ℝ} (N : Matrix (Slot g) (Fin 3) ℝ)
    (P₁ P₂ : Matrix (Fin 3) (Fin g × Fin 3) ℝ) (V₁ V₂ : Matrix (Fin g × Fin 3) (Fin k) ℝ)
    {K₁ K₂ : Matrix (Fin g × Fin 3) (Fin 3) ℝ} (h : D₁ * K₁ = D₂ * K₂) :
    (meetingMatrix D₁ D₂ N P₁ P₂).det *
      (((fromCols V₁ K₁).submatrix id (lastThree hk).symm).det *
        ((fromCols V₂ K₂).submatrix id (lastThree hk).symm).det) =
    (-1) ^ (g + 1) * ((frame hn ((fromCols (D₁ * V₁) (D₂ * V₂)).submatrix id
      (finSumFinEquiv.trans (finCongr hkn)).symm) (D₁ * K₁) N).det *
        (P₁ * K₁ + P₂ * K₂).det) := by
  set X := fromBlocks (fromCols D₁ D₂) N (fromCols P₁ (-P₂)) 0 with hX
  set C : Matrix (((Fin g × Fin 3) ⊕ (Fin g × Fin 3)) ⊕ Fin 3)
      (((Fin k ⊕ Fin 3) ⊕ (Fin k ⊕ Fin 3)) ⊕ Fin 3) ℝ :=
    fromBlocks (fromBlocks (fromCols V₁ K₁) 0 (fromCols 0 (-K₂)) (fromCols V₂ K₂)) 0 0 1 with hC
  have hXC : X * C =
      fromBlocks (fromCols (fromCols (D₁ * V₁) 0) (fromCols (D₂ * V₂) (D₁ * K₁))) N
        (fromCols (fromCols (P₁ * V₁) (P₁ * K₁ + P₂ * K₂))
          (fromCols (-(P₂ * V₂)) (-(P₂ * K₂)))) 0 := by
    rw [hX, hC, fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromBlocks]
    simp only [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      add_zero, zero_add, h]
    congr 1 <;> ext i ((j | j) | (j | j)) <;> simp
  set s := (sideSlots g).sumCongr (Equiv.refl (Fin 3))
  set m := meetingColumns hk
  have hC' : (C.submatrix s.symm m.symm).det =
      ((fromCols V₁ K₁).submatrix id (lastThree hk).symm).det *
        ((fromCols V₂ K₂).submatrix id (lastThree hk).symm).det := by
    have e : C.submatrix s.symm m.symm = (fromBlocks (fromBlocks
        ((fromCols V₁ K₁).submatrix id (lastThree hk).symm) 0
        ((fromCols 0 (-K₂)).submatrix id (lastThree hk).symm)
        ((fromCols V₂ K₂).submatrix id (lastThree hk).symm)) 0 0 1).submatrix s.symm s.symm := by
      ext i j
      obtain ⟨i, rfl⟩ := s.surjective i
      obtain ⟨j, rfl⟩ := s.surjective j
      rw [submatrix_apply, submatrix_apply, s.symm_apply_apply, s.symm_apply_apply]
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
        simp [s, m, C, meetingColumns, Matrix.one_apply]
    rw [e, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_one, mul_one]
  set σ := (frameFirst hn hkn).symm.trans ((regroupSides k).trans m) with hσ
  have hF : ((X * C).submatrix id m.symm).submatrix id σ =
      fromBlocks (frame hn ((fromCols (D₁ * V₁) (D₂ * V₂)).submatrix id
        (finSumFinEquiv.trans (finCongr hkn)).symm) (D₁ * K₁) N) 0
        ((fromCols (fromCols (P₁ * V₁) (-(P₂ * V₂))) (fromCols (-(P₂ * K₂)) 0)).submatrix id
          (((finSumFinEquiv.trans (finCongr hkn)).sumCongr (Equiv.refl _)).trans
            (frameColumns hn)).symm) (P₁ * K₁ + P₂ * K₂) := by
    rw [hXC]
    ext i j
    obtain ⟨j, rfl⟩ := (frameFirst hn hkn).surjective j
    rw [submatrix_apply, submatrix_apply, hσ, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with ((j | j) | (j | j)) | j <;>
      simp [frameFirst, regroupSides, frame, -finSumFinEquiv_apply_right,
        -finSumFinEquiv_apply_left]
  rw [← hC', ← det_fromBlocks_zero₁₂ _ _ (P₁ * K₁ + P₂ * K₂), ← hF, det_permute', hσ,
    sign_regroupSides hn hkn hk, ← det_mul, meetingMatrix, submatrix_mul_equiv]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end ComparisonTheorems.Walker

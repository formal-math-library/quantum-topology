import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix

/-!
# The invertible real matrices with positive determinant are path-connected
-/

noncomputable section

open Matrix

namespace Port

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invertible real matrices. -/
abbrev invertibleMatrices (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Matrix ι ι ℝ) :=
  {A | A.det ≠ 0}

/-- Products of joined invertible matrices are joined. -/
lemma joinedIn_det_ne_zero_mul {A A' B B' : Matrix ι ι ℝ} (hA : JoinedIn (invertibleMatrices ι) A A')
    (hB : JoinedIn (invertibleMatrices ι) B B') : JoinedIn (invertibleMatrices ι) (A * B) (A' * B') := by
  refine ⟨hA.somePath.mul hB.somePath, fun t ↦ ?_⟩
  have h₁ : (hA.somePath t).det ≠ 0 := hA.somePath_mem t
  have h₂ : (hB.somePath t).det ≠ 0 := hB.somePath_mem t
  simpa [det_mul] using mul_ne_zero h₁ h₂

/-- A transvection is joined to the identity. -/
lemma joinedIn_det_ne_zero_transvection {i j : ι} (hij : i ≠ j) (c : ℝ) :
    JoinedIn (invertibleMatrices ι) (transvection i j c) 1 := by
  refine JoinedIn.symm ⟨⟨⟨fun t ↦ transvection i j ((t : ℝ) * c), ?_⟩, by simp, by simp⟩,
    fun t ↦ by
    show (transvection i j ((t : ℝ) * c)).det ≠ 0
    simp [det_transvection_of_ne _ _ hij]⟩
  have : (fun t : unitInterval ↦ transvection i j ((t : ℝ) * c)) =
      fun t : unitInterval ↦ (1 : Matrix ι ι ℝ) + (t : ℝ) • Matrix.single i j c := by
    funext t; simp [transvection, Matrix.smul_single]
  rw [this]
  fun_prop

/-- The diagonal matrix with entry `a` in place `i` and `1` elsewhere. -/
def diagonalEntry (i : ι) (a : ℝ) : Matrix ι ι ℝ := diagonal (Function.update 1 i a)

/-- The determinant of a diagonal matrix with one entry changed. -/
lemma det_diagonalEntry (i : ι) (a : ℝ) : (diagonalEntry i a).det = a := by
  simp [diagonalEntry, Finset.prod_update_of_mem]

/-- Diagonal matrices in one place multiply entrywise. -/
lemma diagonalEntry_mul (i : ι) (a b : ℝ) :
    diagonalEntry i a * diagonalEntry i b = diagonalEntry i (a * b) := by
  rw [diagonalEntry, diagonalEntry, diagonal_mul_diagonal, diagonalEntry]
  congr 1
  funext k
  rcases eq_or_ne k i with rfl | hk <;> simp [*]

/-- A positive diagonal entry is joined to the identity. -/
lemma joinedIn_diagonalEntry_of_pos (i : ι) {a : ℝ} (ha : 0 < a) :
    JoinedIn (invertibleMatrices ι) (diagonalEntry i a) 1 := by
  refine ⟨⟨⟨fun t ↦ diagonalEntry i ((1 - (t : ℝ)) * a + t), ?_⟩, by simp,
    by simp [diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply i).symm]⟩, fun t ↦ ?_⟩
  · exact Continuous.matrix_diagonal (continuous_const.update i (by fun_prop))
  · show (diagonalEntry i ((1 - (t : ℝ)) * a + t)).det ≠ 0
    rw [det_diagonalEntry]
    exact ne_of_gt (convexCombo_pos ha t)
where
  convexCombo_pos {a : ℝ} (ha : 0 < a) (t : unitInterval) : 0 < (1 - (t : ℝ)) * a + t := by
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h, ha]
    · have := mul_nonneg (sub_nonneg.2 t.2.2) ha.le
      linarith

/-- A pair of sign changes is joined to the identity. -/
lemma joinedIn_diagonalEntry_neg_one_mul (i j : ι) :
    JoinedIn (invertibleMatrices ι) (diagonalEntry i (-1) * diagonalEntry j (-1)) 1 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonalEntry_mul]
    simpa using joinedIn_diagonalEntry_of_pos i (a := (-1) * -1) (by norm_num)
  -- a half turn in the plane of `i` and `j` is a product of six transvections
  set R := transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1) with hR
  have h1 : JoinedIn (invertibleMatrices ι) (R * R) 1 := by
    have hR1 : JoinedIn (invertibleMatrices ι) R 1 := by
      simpa using joinedIn_det_ne_zero_mul (joinedIn_det_ne_zero_mul
        (joinedIn_det_ne_zero_transvection hij _) (joinedIn_det_ne_zero_transvection hij.symm _))
        (joinedIn_det_ne_zero_transvection hij _)
    simpa using joinedIn_det_ne_zero_mul hR1 hR1
  convert h1 using 1
  have hR' : R = diagonal (Function.update (Function.update 1 i 0) j 0) + Matrix.single i j (-1)
      + Matrix.single j i 1 := by
    ext a b
    simp only [hR, transvection, add_mul, mul_add, one_mul, mul_one,
      single_mul_single_same, ne_eq, hij.symm, not_false_eq_true, single_mul_single_of_ne]
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, diagonal_apply,
      Matrix.zero_apply, Function.update_apply, Pi.one_apply]
    grind
  rw [hR', diagonalEntry, diagonalEntry, diagonal_mul_diagonal]
  simp only [add_mul, mul_add, diagonal_mul_diagonal, single_mul_single_same, ne_eq, hij, hij.symm,
    not_false_eq_true, single_mul_single_of_ne]
  ext a b
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.single_apply, diagonal_apply,
    Matrix.zero_apply, Function.update_apply, Pi.one_apply]
  grind

/-- A diagonal entry is joined to its sign in a chosen place. -/
lemma joinedIn_diagonalEntry (i₀ i : ι) {a : ℝ} (ha : a ≠ 0) :
    JoinedIn (invertibleMatrices ι) (diagonalEntry i a) (diagonalEntry i₀ (Real.sign a)) := by
  rcases ha.lt_or_gt with h | h
  · have h1 : JoinedIn (invertibleMatrices ι) (diagonalEntry i a) (diagonalEntry i (-1)) := by
      have h2 : JoinedIn (invertibleMatrices ι) (diagonalEntry i (-1)) (diagonalEntry i (-1)) :=
        JoinedIn.refl (by simp [det_diagonalEntry])
      simpa [diagonalEntry_mul] using
        joinedIn_det_ne_zero_mul (joinedIn_diagonalEntry_of_pos i (neg_pos.2 h)) h2
    have h3 : JoinedIn (invertibleMatrices ι) (diagonalEntry i (-1)) (diagonalEntry i₀ (-1)) := by
      have := joinedIn_det_ne_zero_mul (joinedIn_diagonalEntry_neg_one_mul i i₀)
        (JoinedIn.refl (F := (invertibleMatrices ι)) (x := diagonalEntry i₀ (-1)) (by simp [det_diagonalEntry]))
      rw [mul_assoc, diagonalEntry_mul, one_mul] at this
      simpa [diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply i₀).symm] using this
    simpa [Real.sign_of_neg h] using h1.trans h3
  · simpa [Real.sign_of_pos h, diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply i₀).symm]
      using joinedIn_diagonalEntry_of_pos i h

/-- The sign of a product of nonzero reals is the product of the signs. -/
lemma sign_mul_of_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos,
      mul_pos_of_neg_of_neg, ha, hb]

/-- A real matrix with positive determinant is joined to the identity by invertible matrices. -/
theorem joinedIn_det_ne_zero_one {M : Matrix ι ι ℝ} (hM : 0 < M.det) : JoinedIn (invertibleMatrices ι) M 1 := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim M 1]; exact JoinedIn.refl (by simp)
  suffices H : JoinedIn (invertibleMatrices ι) M (diagonalEntry i₀ (Real.sign M.det)) by
    simpa [Real.sign_of_pos hM, diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply i₀).symm]
      using H
  have hone : diagonalEntry i₀ 1 = 1 := by
    simp [diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply i₀).symm]
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun A ↦ JoinedIn (invertibleMatrices ι) A (diagonalEntry i₀ (Real.sign A.det))) M hM.ne' ?_ ?_ ?_
  · intro D hD
    have key : ∀ s : Finset ι, JoinedIn (invertibleMatrices ι) (diagonal fun k ↦ if k ∈ s then D k else 1)
        (diagonalEntry i₀ (Real.sign (∏ k ∈ s, D k))) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa [hone, Real.sign_one] using JoinedIn.refl (F := (invertibleMatrices ι)) (x := 1) (by simp)
      | insert a s has ih =>
        have hDa : D a ≠ 0 := by
          simp only [det_diagonal, Finset.prod_ne_zero_iff] at hD
          exact hD a (Finset.mem_univ a)
        have := joinedIn_det_ne_zero_mul (joinedIn_diagonalEntry i₀ a hDa) ih
        convert this using 1
        · rw [diagonalEntry, diagonal_mul_diagonal]
          congr 1
          funext k
          rcases eq_or_ne k a with rfl | hk <;> simp [*]
        · rw [diagonalEntry_mul, Finset.prod_insert has, sign_mul_of_ne_zero hDa]
          simp only [det_diagonal, Finset.prod_ne_zero_iff] at hD ⊢
          exact fun k _ ↦ hD k (Finset.mem_univ k)
    simpa [det_diagonal] using key Finset.univ
  · intro t
    simpa [hone, TransvectionStruct.toMatrix, det_transvection_of_ne _ _ t.hij] using
      joinedIn_det_ne_zero_transvection t.hij t.c
  · intro A B hA' hB' hA hB
    rw [det_mul, sign_mul_of_ne_zero hA' hB', ← diagonalEntry_mul]
    exact joinedIn_det_ne_zero_mul hA hB

end Port

/-
Specialised Schur functions of the diagrams with two boxes.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.SymmetricFunction.PowerSumSpecialization
import Canon.SymmetricFunction.Skew
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# Two boxes

A specialisation through power sums sends twice the Schur functions of a row and of a column of
two boxes to `p₁² + p₂` and `p₁² - p₂`.  The framing numbers and transposes of the two diagrams
and the skew sum over the empty diagram are recorded with them.
-/

noncomputable section

namespace SymmetricFunction.TwoBoxes

open YoungDiagram MvPolynomial

/-- The lengths and the framing number of a row of two boxes. -/
theorem row_values :
    (ofRowLens [2] (by decide)).colLen 0 = 1 ∧ (ofRowLens [2] (by decide)).rowLen 0 = 2 ∧
      (ofRowLens [2] (by decide)).kappa = 2 := by
  have hc : (ofRowLens [2] (by decide)).colLen 0 = 1 :=
    SmallDiagrams.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens]
  have hr : (ofRowLens [2] (by decide)).rowLen 0 = 2 :=
    SmallDiagrams.rowLen_eq fun j => by simp [mem_ofRowLens]
  exact ⟨hc, hr, by simp [YoungDiagram.kappa, hc, hr]⟩

/-- The lengths and the framing number of a column of two boxes. -/
theorem column_values :
    (ofRowLens [1, 1] (by decide)).colLen 0 = 2 ∧ (ofRowLens [1, 1] (by decide)).rowLen 0 = 1 ∧
      (ofRowLens [1, 1] (by decide)).rowLen 1 = 1 ∧
      (ofRowLens [1, 1] (by decide)).kappa = -2 := by
  have hc : (ofRowLens [1, 1] (by decide)).colLen 0 = 2 :=
    SmallDiagrams.colLen_eq fun i => by rcases i with _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    SmallDiagrams.rowLen_eq fun j => by simp [mem_ofRowLens]
  have h1 : (ofRowLens [1, 1] (by decide)).rowLen 1 = 1 :=
    SmallDiagrams.rowLen_eq fun j => by simp [mem_ofRowLens]
  exact ⟨hc, h0, h1, by simp [YoungDiagram.kappa, hc, h0, h1, Finset.sum_range_succ]⟩

/-- The row and the column of two boxes are transposes of each other. -/
theorem transpose_values :
    (ofRowLens [2] (by decide)).transpose = ofRowLens [1, 1] (by decide) ∧
      (ofRowLens [1, 1] (by decide)).transpose = ofRowLens [2] (by decide) :=
  ⟨YoungDiagram.ext (by decide), YoungDiagram.ext (by decide)⟩

/-- The Schur function of a column of two boxes. -/
theorem schur_column (R : Type*) [CommRing R] :
    schur R (ofRowLens [1, 1] (by decide)) = X 0 * X 0 - X 1 := by
  obtain ⟨hc, h0, h1, -⟩ := column_values
  rw [schur, ← Matrix.det_submatrix_equiv_self (finCongr hc.symm), Matrix.det_fin_two]
  simp [Matrix.submatrix_apply, complete, h0, h1]

/-- `X ^ n - 1` is not zero for `n > 0`. -/
theorem ratFunc_pow_sub_one_ne_zero (n : ℕ) (hn : 0 < n) :
    (RatFunc.X : RatFunc ℚ) ^ n - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_pow_sub_C_ne_zero hn 1)

variable {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ → K)

/-- A specialisation on a row and on a column of two boxes, twice. -/
theorem two_mul_specializePowerSum :
    2 * specializePowerSum p (schur ℚ (ofRowLens [2] (by decide))) = p 1 * p 1 + p 2 ∧
      2 * specializePowerSum p (schur ℚ (ofRowLens [1, 1] (by decide))) = p 1 * p 1 - p 2 := by
  obtain ⟨hc, hr, -⟩ := row_values
  have h1 : completeOfPowerSum p 1 = p 1 := by simp [completeOfPowerSum]
  have h2 : 2 * completeOfPowerSum p 2 = p 1 * p 1 + p 2 := by
    have h : (2 : K) = algebraMap ℚ K 2 := (map_ofNat _ 2).symm
    simp [completeOfPowerSum, Fin.sum_univ_succ, Algebra.smul_def]
    rw [← mul_assoc, h, ← map_mul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [SmallDiagrams.schur_row_eq_X ℚ (n := 1) hc hr, specializePowerSum, aeval_X]
    exact h2
  · rw [schur_column, map_sub, map_mul, specializePowerSum, aeval_X, aeval_X, h1]
    linear_combination -h2

/-- Over the empty diagram only the empty skew diagram contributes, with value `1`. -/
theorem finsum_skewSchur_bot {A : Type*} [CommRing A] [Algebra ℚ A]
    (f g : MvPolynomial ℕ ℚ →ₐ[ℚ] A) :
    (∑ᶠ η : YoungDiagram, f (skewSchur ℚ ⊥ η) * g (skewSchur ℚ ⊥ η)) = 1 := by
  have h1 : skewSchur ℚ (⊥ : YoungDiagram) ⊥ = 1 := by
    have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := by
      rw [SmallDiagrams.colLen_eq (k := 0) fun i => by simp]
      infer_instance
    rw [skewSchur, if_pos le_rfl, Matrix.det_isEmpty]
  rw [finsum_eq_single _ ⊥ fun η hη => ?_, h1, map_one, map_one, mul_one]
  rw [skewSchur, if_neg fun hle => hη (le_bot_iff.1 hle), map_zero, zero_mul]

end SymmetricFunction.TwoBoxes

end

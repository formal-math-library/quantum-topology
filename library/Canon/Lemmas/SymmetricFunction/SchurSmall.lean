/-
The Schur functions of one and two boxes in power sums.
-/
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.SymmetricFunction.PowerSumSpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Schur functions of at most two boxes in power sums

The variable with index `m` stands for `p_(m+1)`.

## Main results

* `SymmetricFunction.specializePowerSum_schur_box`: `s₁ = p₁`.
* `SymmetricFunction.specializePowerSum_schur_row`: `2 s₂ = p₁² + p₂`.
* `SymmetricFunction.specializePowerSum_schur_column`: `2 s₁₁ = p₁² - p₂`.
-/

noncomputable section

open MvPolynomial YoungDiagram

namespace SymmetricFunction

/-- The Schur function of a diagram with known rows as a determinant of that size. -/
theorem schur_eq_det_of_rows {μ : YoungDiagram} {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    schur ℚ μ = JacobiTrudi.jtDet (fun k : ℕ => complete ℚ (k : ℤ))
      fun i : Fin N => μ.rowLen i := by
  refine JacobiTrudi.map_schur (RingHom.id _) (by simp [complete]) (fun m => ?_) μ hN
  simp only [RingHom.id_apply, complete]
  rw [if_neg (by omega), if_neg (by omega)]
  simp

/-- One box gives `p₁`. -/
theorem specializePowerSum_schur_box :
    specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ))
        (schur ℚ (ofRowLens [1] (by decide))) = X 0 := by
  have hc : (ofRowLens [1] (by decide)).colLen 0 = 1 :=
    eq_of_forall_lt_iff fun i => by
      rw [← mem_iff_lt_colLen]; rcases i with _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1] (by decide)).rowLen 0 = 1 :=
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [mem_ofRowLens]
  rw [schur_eq_det_of_rows hc.le, JacobiTrudi.jtDet]
  simp [Matrix.det_unique, h0, JacobiTrudi.extend, complete, specializePowerSum,
    completeOfPowerSum]

/-- A row of two boxes gives `(p₁² + p₂) / 2`. -/
theorem specializePowerSum_schur_row :
    specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ))
        (schur ℚ (ofRowLens [2] (by decide))) =
      C (1 / 2) * X 0 ^ 2 + C (1 / 2) * X 1 := by
  have hc : (ofRowLens [2] (by decide)).colLen 0 = 1 :=
    eq_of_forall_lt_iff fun i => by
      rw [← mem_iff_lt_colLen]; rcases i with _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [2] (by decide)).rowLen 0 = 2 :=
    eq_of_forall_lt_iff fun j => by
      rw [← mem_iff_lt_rowLen]; rcases j with _ | _ | j <;> simp [mem_ofRowLens]
  refine MvPolynomial.funext fun x => ?_
  rw [schur_eq_det_of_rows hc.le, JacobiTrudi.jtDet]
  simp [Matrix.det_unique, h0, JacobiTrudi.extend, complete, specializePowerSum,
    completeOfPowerSum, Fin.sum_univ_succ]
  ring

/-- A column of two boxes gives `(p₁² - p₂) / 2`. -/
theorem specializePowerSum_schur_column :
    specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ))
        (schur ℚ (ofRowLens [1, 1] (by decide))) =
      C (1 / 2) * X 0 ^ 2 - C (1 / 2) * X 1 := by
  have hc : (ofRowLens [1, 1] (by decide)).colLen 0 = 2 :=
    eq_of_forall_lt_iff fun i => by
      rw [← mem_iff_lt_colLen]; rcases i with _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1, 1] (by decide)).rowLen 0 = 1 :=
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [mem_ofRowLens]
  have h1 : (ofRowLens [1, 1] (by decide)).rowLen 1 = 1 :=
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [mem_ofRowLens]
  refine MvPolynomial.funext fun x => ?_
  rw [schur_eq_det_of_rows hc.le, JacobiTrudi.jtDet, Matrix.det_fin_two]
  simp [h0, h1, JacobiTrudi.extend, complete, specializePowerSum, completeOfPowerSum,
    Fin.sum_univ_succ]
  ring

/-- One box takes the first value under every specialisation. -/
theorem specializePowerSum_box {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ → K) :
    specializePowerSum p (schur ℚ (ofRowLens [1] (by decide))) = p 1 := by
  have hc : (ofRowLens [1] (by decide)).colLen 0 = 1 :=
    eq_of_forall_lt_iff fun i => by
      rw [← mem_iff_lt_colLen]; rcases i with _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [1] (by decide)).rowLen 0 = 1 :=
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [mem_ofRowLens]
  rw [schur_eq_det_of_rows hc.le, JacobiTrudi.jtDet]
  simp [Matrix.det_unique, h0, JacobiTrudi.extend, complete, specializePowerSum,
    completeOfPowerSum]

end SymmetricFunction

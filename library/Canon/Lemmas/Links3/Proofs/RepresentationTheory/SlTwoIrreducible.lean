import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.LieSuper.SlTwoTrace.Power
import Canon.Lemmas.Ptolemy.SymPowerDerivative

/-!
# The irreducible representations of `sl₂` and of `SL(2, ℂ)`

`SlTwoTrace.rep n a b c` is the matrix of the element `a H + b E + c F` of the Lie algebra `sl₂` in
its irreducible representation of dimension `n`.  The official irreducible representation
`Ptolemy.symPowerRep n` is one of the group `SL(2, ℂ)`.  The first is the derivative of the second:
the exponential carries one to the other, and this determines the matrices `SlTwoTrace.rep n a b c`.

## Main results

* `Published3.Links.SlTwo.symPowerRep_exp`: the exponential.
* `Published3.Links.SlTwo.eq_rep_of_symPowerRep_exp`: no other matrix has this property.
-/

open Matrix Gauge
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Published3.Links.SlTwo

/-- The derivative at the identity of the official representation of `SL(2, ℂ)` is the
representation of `sl₂`. -/
theorem pushLie_eq_rep (n : ℕ) (a b c : ℂ) :
    pushLie (Ptolemy.symPowerExtension n) !![a, b; c, -a] = SlTwoTrace.rep n a b c := by
  rw [Ptolemy.pushLie_symPowerExtension n (by simp [Matrix.trace_fin_two])]
  ext i j
  have hj : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℕ) := by
    have := j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Ptolemy.weightMatrix, Ptolemy.raiseMatrix, Ptolemy.lowerMatrix, SlTwoTrace.rep,
    SlTwoTrace.weight, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Fin.ext_iff, smul_eq_mul]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · simp [h.ne, eq_comm (a := (i : ℕ) + 1), show ¬(j : ℕ) + 1 = i by omega,
      show ¬(i : ℕ) = j + 1 by omega, mul_comm]
  · simp [h, hj]
    ring
  · simp [h.ne', eq_comm (a := (j : ℕ) + 1), show ¬(i : ℕ) + 1 = j by omega,
      show ¬(j : ℕ) = i + 1 by omega, hj, mul_comm]

/-- A differentiable multiplicative map of matrices commutes with the exponential. -/
theorem map_exp_eq {n : ℕ} {φ : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin n) (Fin n) ℂ}
    (hφ : Differentiable ℝ φ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    φ (NormedSpace.exp X) = NormedSpace.exp (pushLie φ X) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => φ (NormedSpace.exp (t • X)) * NormedSpace.exp (t • -pushLie φ X)) 0 t := by
    have h1 := (hφ _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)
    have h2 := fderiv_apply_mul hφ (NormedSpace.exp (t • X)) X 1
    rw [mul_one, mul_one, map_one, mul_one] at h2
    rw [h2] at h1
    refine (h1.mul (hasDerivAt_exp_smul_const' (-pushLie φ X) t)).congr_deriv ?_
    simp [mul_assoc]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, map_one, mul_one] at h
  rw [← mul_one (φ _), ← NormedSpace.exp_zero (𝔸 := Matrix (Fin n) (Fin n) ℂ),
    ← neg_add_cancel (pushLie φ X),
    NormedSpace.exp_add_of_commute (Commute.refl (pushLie φ X)).neg_left, ← mul_assoc, h, one_mul]

/-- **The exponential.**  The official representation of dimension `n` carries the exponential of an
element of `sl₂` to the exponential of the matrix of this element. -/
theorem symPowerRep_exp (n : ℕ) (a b c : ℂ) {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp !![a, b; c, -a]) :
    (Ptolemy.symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp (SlTwoTrace.rep n a b c) := by
  rw [Ptolemy.coe_symPowerRep, hg, map_exp_eq (Ptolemy.differentiable_symPowerExtension n),
    pushLie_eq_rep]

/-- The matrix of an element of `sl₂` is determined by the exponentials of its multiples, and so by
the official representation. -/
theorem eq_rep_of_symPowerRep_exp {n : ℕ} {a b c : ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ (t : ℝ) (g : SpecialLinearGroup (Fin 2) ℂ),
      (g : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp (t • !![a, b; c, -a]) →
        (Ptolemy.symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp (t • M)) :
    M = SlTwoTrace.rep n a b c := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  have he (t : ℝ) : NormedSpace.exp (t • M) = NormedSpace.exp (t • SlTwoTrace.rep n a b c) := by
    obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℂ,
        (g : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp (t • !![a, b; c, -a]) :=
      ⟨⟨_, by rw [det_exp_fin_two]; simp [Matrix.trace_fin_two]⟩, rfl⟩
    rw [← hM t g hg, Ptolemy.coe_symPowerRep, hg,
      map_exp_eq (Ptolemy.differentiable_symPowerExtension n), map_smul, pushLie_eq_rep]
  have h1 := hasDerivAt_exp_smul_const M (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (SlTwoTrace.rep n a b c) (0 : ℝ)
  rw [funext he] at h1
  simpa using h1.unique h2

end Published3.Links.SlTwo

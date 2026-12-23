/-
The evaluation module of the quantum loop algebra of `sl(2)` at exponential parameters.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Evaluation modules of the quantum loop algebra of `𝔰𝔩₂`

The module at `exp(2πib)` over the algebra at `q = exp(πiħ)`, on the space of the evaluation module
at `a` of the Yangian, and the matrices of its generators.
-/

noncomputable section

namespace LoopEvalSlTwo

open QuantumGroup YangianEvalSlTwo

/-- The parameter `q = exp(πiħ)`. -/
abbrev qOf (h : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I * h)) (Complex.exp_ne_zero _)

/-- The number `exp(2πia)`. -/
abbrev alphaOf (a : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * a)) (Complex.exp_ne_zero _)

/-- For `ħ` not an integer `q ≠ q⁻¹`. -/
theorem qPow_ne {h : ℂ} (hh : ∀ n : ℤ, h ≠ n) :
    (QuantumAffine.qPow CartanDatum.slTwo (qOf h) 0 : ℂ) -
      ((QuantumAffine.qPow CartanDatum.slTwo (qOf h) 0)⁻¹ : ℂˣ) ≠ 0 := by
  have e : QuantumAffine.qPow CartanDatum.slTwo (qOf h) 0 = qOf h := pow_one _
  rw [e, Units.val_inv_eq_inv_val, Units.val_mk0, sub_ne_zero, ← Complex.exp_neg, Ne,
    Complex.exp_eq_exp_iff_exists_int]
  rintro ⟨n, hn⟩
  refine hh n (mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_)
  linear_combination hn

variable {h : ℂ}

/-- A loop module structure on the evaluation space. -/
abbrev LoopEval (hh : ∀ n : ℤ, h ≠ n) (b : ℂ) : Type :=
  RepModule (QuantumAffine.evalEnd CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh))

/-- The identification of the two evaluation modules. -/
def evalEquiv (hh : ∀ n : ℤ, h ≠ n) (a b : ℂ) : Eval h a ≃ₗ[ℂ] LoopEval hh b :=
  RepModule.of (QuantumAffine.evalEnd CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh))

/-- An element of the loop algebra acts by its matrix. -/
theorem evalEquiv_smul (hh : ∀ n : ℤ, h ≠ n) (a b : ℂ)
    (z : QuantumAffine CartanDatum.slTwo (qOf h)) (v : Eval h a) :
    (evalEquiv hh a b).symm (z • evalEquiv hh a b v) = evalEnd h a
      (QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh) z) v :=
  rfl

/-- The matrices of the loop generators `x^±_k`. -/
theorem evalRep_x (hh : ∀ n : ℤ, h ≠ n) (b : ℂ) (s : Bool) (k : ℤ) :
    QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh)
        (QuantumAffine.x CartanDatum.slTwo (qOf h) (if s then 1 else -1) 0 k) =
      Complex.exp (2 * Real.pi * Complex.I * k * b) •
        (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
  have e : ((alphaOf b ^ k : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * k * b) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]
    congr 1
    ring
  rw [← e]
  cases s <;> simp [QuantumAffine.evalRep, QuantumAffine.x, QuantumAffine.freeX,
    QuantumAffine.evalGen]

/-- The matrices of the `φ^+_k`. -/
theorem evalRep_phi_pos (hh : ∀ n : ℤ, h ≠ n) (b : ℂ) (k : ℕ) :
    QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh)
        (QuantumAffine.phi CartanDatum.slTwo (qOf h) 1 0 k) =
      Matrix.diagonal ![(if k = 0 then (qOf h : ℂ) else (qOf h : ℂ) - (qOf h : ℂ)⁻¹) *
          (alphaOf b : ℂ) ^ k,
        (if k = 0 then (qOf h : ℂ)⁻¹ else (qOf h : ℂ)⁻¹ - (qOf h : ℂ)) * (alphaOf b : ℂ) ^ k] := by
  have e : QuantumAffine.qPow CartanDatum.slTwo (qOf h) 0 = qOf h := pow_one _
  rw [QuantumAffine.evalRep, QuantumAffine.phi, QuantumAffine.lift_mk,
    QuantumAffine.eval_freePhi (alphaOf b), e]
  rcases k with _ | k
  · simp [QuantumAffine.evalGen, e]
  · rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      ← Matrix.diagonal_smul, zpow_natCast, Units.val_pow_eq_pow_val]
    congr 1
    ext j
    fin_cases j <;> simp [Units.val_inv_eq_inv_val]
    ring

/-- The matrices of the `φ^-_{-k}`. -/
theorem evalRep_phi_neg (hh : ∀ n : ℤ, h ≠ n) (b : ℂ) (k : ℕ) :
    QuantumAffine.evalRep CartanDatum.slTwo (qOf h) (alphaOf b) (qPow_ne hh)
        (QuantumAffine.phi CartanDatum.slTwo (qOf h) (-1) 0 (-(k : ℤ))) =
      Matrix.diagonal ![(if k = 0 then (qOf h : ℂ)⁻¹ else (qOf h : ℂ)⁻¹ - (qOf h : ℂ)) *
          ((alphaOf b : ℂ)⁻¹) ^ k,
        (if k = 0 then (qOf h : ℂ) else (qOf h : ℂ) - (qOf h : ℂ)⁻¹) *
          ((alphaOf b : ℂ)⁻¹) ^ k] := by
  have e : QuantumAffine.qPow CartanDatum.slTwo (qOf h) 0 = qOf h := pow_one _
  rw [QuantumAffine.evalRep, QuantumAffine.phi, QuantumAffine.lift_mk,
    QuantumAffine.eval_freePhi (alphaOf b), e]
  rcases k with _ | k
  · simp [QuantumAffine.evalGen, e, Units.val_inv_eq_inv_val]
  · rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      ← Matrix.diagonal_smul, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    congr 1

    ext j
    fin_cases j <;> simp [Units.val_inv_eq_inv_val] <;> ring

end LoopEvalSlTwo

end

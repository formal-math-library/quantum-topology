/-
The operators of the two-dimensional evaluation module of the Yangian of sl(2).
-/
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwoModule
import Canon.QuantumGroup.Yangian.Poles

/-!
# The operators of the evaluation module of the Yangian of `𝔰𝔩₂`

The operators `ξ_r`, `x^±_r` of the module `YangianEvalSlTwo.Eval`.
-/

noncomputable section

namespace YangianEvalSlTwo

open QuantumGroup QuantumGroup.Yangian

variable {h a : ℂ}

/-- The operators `x^±_r` are `a^r` times matrix units. -/
theorem xOp_eval (s : Bool) (r : ℕ) :
    xOp CartanDatum.slTwo h (Eval h a) s 0 r =
      a ^ r • evalEnd h a (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
  refine LinearMap.ext fun v => ?_
  change evalHom h a (x CartanDatum.slTwo h s 0 r) v = _
  refine LinearMap.congr_fun ?_ v
  rw [← map_smul]
  simp only [evalHom, x, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  refine congrArg (evalEnd h a) ?_
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [evalVal]

/-- The operators `ξ_r` are `a^r` times `diag(1, -1)`. -/
theorem xiOp_eval (r : ℕ) :
    xiOp CartanDatum.slTwo h (Eval h a) 0 r = a ^ r • evalEnd h a !![1, 0; 0, -1] := by
  refine LinearMap.ext fun v => ?_
  change evalHom h a (xi CartanDatum.slTwo h 0 r) v = _
  refine LinearMap.congr_fun ?_ v
  rw [← map_smul]
  simp only [evalHom, xi, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  refine congrArg (evalEnd h a) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalVal]

/-- An endomorphism given by a nonzero matrix is nonzero. -/
theorem evalEnd_ne_zero {m : Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2) (hm : m i j ≠ 0) :
    evalEnd h a m ≠ 0 := fun e => hm <| by
  have : m = 0 := (evalEnd h a).injective (by rw [e, map_zero])
  simp [this]

/-- The standard basis of an evaluation module. -/
def evalBasis (h a : ℂ) : Module.Basis (Fin 2) ℂ (Eval h a) :=
  Pi.basisFun ℂ (Fin 2)

/-- Diagonal matrices as endomorphisms of the evaluation module. -/
def evalDiag (h a : ℂ) : (Fin 2 → ℂ) →+* Module.End ℂ (Eval h a) :=
  (evalEnd h a).toRingEquiv.toRingHom.comp (Matrix.diagonalRingHom (Fin 2) ℂ)

/-- The action of `ξ_r` on a vector. -/
theorem xiOp_eval_apply (r : ℕ) (v : Eval h a) :
    (xiOp CartanDatum.slTwo h (Eval h a) 0 r v : Fin 2 → ℂ) =
      ![a ^ r * (v : Fin 2 → ℂ) 0, -(a ^ r * (v : Fin 2 → ℂ) 1)] := by
  rw [xiOp_eval]
  change a ^ r • Matrix.mulVec !![(1 : ℂ), 0; 0, -1] (v : Fin 2 → ℂ) = _
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- The first coordinate of a vector of the evaluation module. -/
abbrev coord (v : Eval h a) (j : Fin 2) : ℂ :=
  (v : Fin 2 → ℂ) j

/-- A functional at a diagonal operator. -/
theorem dual_evalDiag (f : Fin 2 → ℂ) (φ : Module.Dual ℂ (Eval h a)) (v : Eval h a) :
    φ (evalDiag h a f v) = f 0 * (coord v 0 * φ (topVector h a)) +
      f 1 * (coord v 1 * φ (bottomVector h a)) := by
  have e : evalDiag h a f v = (f 0 * coord v 0) • topVector h a +
      (f 1 * coord v 1) • bottomVector h a := by
    change Matrix.mulVec (Matrix.diagonal f) (v : Fin 2 → ℂ) =
      (f 0 * coord v 0) • (![1, 0] : Fin 2 → ℂ) + (f 1 * coord v 1) • (![0, 1] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [Matrix.mulVec_diagonal, coord, topVector, bottomVector] <;> exact Matrix.mulVec_diagonal ..
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The operator of `x^±`, without its scalar. -/
abbrev unitOp (h a : ℂ) (s : Bool) : Module.End ℂ (Eval h a) :=
  evalEnd h a (if s then !![0, 1; 0, 0] else !![0, 0; 1, 0])

/-- A diagonal operator after `x^±` is the diagonal entry at the target times `x^±`. -/
theorem evalDiag_unitOp (f : Fin 2 → ℂ) (s : Bool) :
    evalDiag h a f * unitOp h a s = (if s then f 0 else f 1) • unitOp h a s := by
  rw [unitOp, ← map_smul]
  change evalEnd h a (Matrix.diagonal f) * _ = _
  rw [← map_mul]
  refine congrArg (evalEnd h a) ?_
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- On an eigenvector of `ξ_0` either `x^±` vanishes or the eigenvalue is `∓1`. -/
theorem unitOp_eq_zero_or_eigenvalue (s : Bool) (m : ℂ) (v : Eval h a)
    (hv : xiOp CartanDatum.slTwo h (Eval h a) 0 0 v = m • v) :
    unitOp h a s v = 0 ∨ m = -sgn s := by
  have hv' := (xiOp_eval_apply 0 v).symm.trans hv
  have e0 : coord v 0 = m * coord v 0 := by
    simpa [coord] using (congrFun hv' 0).trans (Pi.smul_apply m (v : Fin 2 → ℂ) 0)
  have e1 : -coord v 1 = m * coord v 1 := by
    simpa [coord] using (congrFun hv' 1).trans (Pi.smul_apply m (v : Fin 2 → ℂ) 1)
  cases s
  · by_cases hc : coord v 0 = 0
    · refine Or.inl (funext fun j => ?_)
      change Matrix.mulVec !![(0 : ℂ), 0; 1, 0] (v : Fin 2 → ℂ) j = 0
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, coord] at hc ⊢
      exact hc
    · refine Or.inr (mul_right_cancel₀ hc ?_)
      simp [sgn, ← e0]
  · by_cases hc : coord v 1 = 0
    · refine Or.inl (funext fun j => ?_)
      change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] (v : Fin 2 → ℂ) j = 0
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, coord] at hc ⊢
      exact hc
    · refine Or.inr (mul_right_cancel₀ hc ?_)
      simp [sgn, ← e1]

end YangianEvalSlTwo

end

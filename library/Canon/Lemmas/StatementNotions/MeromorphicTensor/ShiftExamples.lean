/-
Evaluation modules moved by a shift.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeModule
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.QuantumGroup.Yangian.DrinfeldTensor

/-!
# Evaluation modules moved by a shift

The generators act on the evaluation module at `a + s` as their shifts by `s` act on that at `a`;
on the vector modules of quantum affine `sl(3)` at two parameters they differ by powers.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable (h a s : ℂ)

/-- The identity of `ℂ²`, from the evaluation module at `b` to that at `a`. -/
def evalId (b : ℂ) : Eval h b →ₗ[ℂ] Eval h a :=
  (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))

/-- The raising and lowering generators at any two parameters differ by the power. -/
theorem evalId_x (b : ℂ) (ε : Bool) (i : Fin 1) (r : ℕ) (v : Eval h b) :
    evalId h a b (x CartanDatum.slTwo h ε i r • v) = b ^ r • unitOp h a ε (evalId h a b v) := by
  obtain rfl := Subsingleton.elim i 0
  change evalId h a b (xOp CartanDatum.slTwo h (Eval h b) ε 0 r v) = _
  rw [xOp_eval]
  rfl

/-- The commuting generators at any two parameters differ by the power. -/
theorem evalId_xi (b : ℂ) (i : Fin 1) (r : ℕ) (v : Eval h b) :
    evalId h a b (xi CartanDatum.slTwo h i r • v) =
      b ^ r • evalEnd h a !![1, 0; 0, -1] (evalId h a b v) := by
  obtain rfl := Subsingleton.elim i 0
  change evalId h a b (xiOp CartanDatum.slTwo h (Eval h b) 0 r v) = _
  rw [xiOp_eval]
  rfl

/-- The shifted raising and lowering generators. -/
theorem shiftedOp_x_eval (ε : Bool) (i : Fin 1) (r : ℕ) (v : Eval h a) :
    shiftedOp (fun k => x CartanDatum.slTwo h ε i k • v) s r =
      (a + s) ^ r • unitOp h a ε v := by
  obtain rfl := Subsingleton.elim i 0
  change shiftedOp (fun k => xOp CartanDatum.slTwo h (Eval h a) ε 0 k v) s r = _
  rw [shiftedOp, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [xOp_eval, LinearMap.smul_apply, smul_smul]
  ring_nf

/-- The shifted commuting generators. -/
theorem shiftedOp_xi_eval (i : Fin 1) (r : ℕ) (v : Eval h a) :
    shiftedOp (fun k => xi CartanDatum.slTwo h i k • v) s r =
      (a + s) ^ r • evalEnd h a !![1, 0; 0, -1] v := by
  obtain rfl := Subsingleton.elim i 0
  change shiftedOp (fun k => xiOp CartanDatum.slTwo h (Eval h a) 0 k v) s r = _
  rw [shiftedOp, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [xiOp_eval, LinearMap.smul_apply, smul_smul]
  ring_nf

/-- `x^+` moves the bottom vector to the top one. -/
theorem unitOp_true_bottomVector :
    unitOp h a true (bottomVector h a) = topVector h a := by
  change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] ![0, 1] = ![1, 0]
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- The top vector is not zero. -/
theorem topVector_ne_zero : topVector h a ≠ 0 := fun e => by
  have := congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from e) 0
  simp at this

open QuantumGroup.QuantumAffine in
/-- The identity of `ℂ³`, from the vector module at `aζ` to that at `a`. -/
def vectorId {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) (ζ : ℂˣ) :
    RepModule (slThreeEnd (a * ζ) hv) →ₗ[ℂ] RepModule (slThreeEnd a hv) :=
  ((RepModule.of (slThreeEnd (a * ζ) hv)).symm.trans (RepModule.of (slThreeEnd a hv))).toLinearMap

open QuantumGroup.QuantumAffine in
/-- `x^+_{0,1}` takes the second basis vector of the vector module to `a` times the first. -/
theorem x_one_smul_vector {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) :
    QuantumAffine.x (CartanDatum.typeA 2) q 1 0 1 •
        RepModule.of (slThreeEnd a hv) (Pi.single 1 1) =
      (a : ℂ) • RepModule.of (slThreeEnd a hv) (Pi.single 0 1) := by
  rw [slThree_smul_of, ← map_smul]
  congr 1
  funext p
  fin_cases p <;>
    simp [slThreeRep, QuantumAffine.x, freeX, slThreeGen, Matrix.mulVec, dotProduct,
      Matrix.single, Fin.sum_univ_three]

open QuantumGroup.QuantumAffine in
/-- The first basis vector is not zero. -/
theorem vector_single_ne_zero {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) :
    RepModule.of (slThreeEnd a hv) (Pi.single 0 1) ≠ 0 := fun e => by
  have := congrFun ((RepModule.of (slThreeEnd a hv)).map_eq_zero_iff.1 e) 0
  simp at this

end StatementNotions.MeromorphicTensor

end

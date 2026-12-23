import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Twist
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Lie algebra of `SL(2, ℂ)` in coordinates

Trace-free matrices `!![a, b; c, -a]` as triples `(a, b, c)`, the trace-free part of a matrix,
which is a chart of `SL(2, ℂ)` at the identity that commutes with every conjugation, and the
action of isometries on the algebra.

## Main results

* `Canon.Sl2.adjoint`
* `Canon.Sl2.ofMatrix_twist`
-/

noncomputable section

open scoped MatrixGroups ComplexConjugate

namespace Canon

open UpperHalfSpace3

/-- The Lie algebra `𝔰𝔩(2, ℂ)` in the coordinates `(a, b, c)` of `!![a, b; c, -a]`. -/
abbrev Sl2 : Type := EuclideanSpace ℂ (Fin 3)

namespace Sl2

/-- The trace-free matrix with given coordinates. -/
def toMatrix (X : Sl2) : Matrix (Fin 2) (Fin 2) ℂ := !![X 0, X 1; X 2, -X 0]

/-- The coordinates of the trace-free part of a matrix. -/
def ofMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Sl2 := !₂[(M 0 0 - M 1 1) / 2, M 0 1, M 1 0]

/-- The coordinates of the matrix with given coordinates. -/
theorem ofMatrix_toMatrix (X : Sl2) : ofMatrix (toMatrix X) = X := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ofMatrix, toMatrix]

/-- The trace-free part is additive. -/
theorem ofMatrix_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    ofMatrix (M + N) = ofMatrix M + ofMatrix N := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ofMatrix]
  ring

/-- The trace-free part of a multiple. -/
theorem ofMatrix_smul (z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ofMatrix (z • M) = z • ofMatrix M := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ofMatrix]
  ring

/-- Conjugation by a special linear matrix commutes with taking trace-free parts. -/
theorem ofMatrix_conj (A : SL(2, ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ofMatrix (A.1 * M * (A⁻¹).1) = ofMatrix (A.1 * toMatrix (ofMatrix M) * (A⁻¹).1) := by
  have hM : M = toMatrix (ofMatrix M) + ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix] <;> ring
  have h1 : ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [ofMatrix]
  conv_lhs => rw [hM]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Matrix.SpecialLinearGroup.coe_mul A A⁻¹, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, ofMatrix_add, ofMatrix_smul, h1, smul_zero, add_zero]

/-- The action of an isometry on the Lie algebra, real-linear and, for a Poincaré extension,
complex-linear. -/
def adjoint (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Sl2 →L[ℝ] Sl2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ofMatrix ((exists_matrix_smul γ).choose.1 *
        cond (exists_matrix_smul γ).choose_spec.choose ((toMatrix X).map conj) (toMatrix X) *
          ((exists_matrix_smul γ).choose⁻¹).1)
      map_add' := fun X Y => by
        rw [show toMatrix (X + Y) = toMatrix X + toMatrix Y by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix]; ring]
        cases (exists_matrix_smul γ).choose_spec.choose <;>
          simp [Matrix.mul_add, Matrix.add_mul, ofMatrix_add, Matrix.map_add]
      map_smul' := fun r X => by
        rw [show toMatrix (r • X) = (r : ℂ) • toMatrix X by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix, Complex.real_smul]]
        have hmap : ((r : ℂ) • toMatrix X).map conj = (r : ℂ) • (toMatrix X).map conj := by
          ext i j
          simp
        have hr : ∀ Z : Sl2, r • Z = (r : ℂ) • Z := fun Z =>
          RCLike.real_smul_eq_coe_smul (K := ℂ) r Z
        cases (exists_matrix_smul γ).choose_spec.choose <;>
          simp only [cond_true, cond_false, hmap, Matrix.mul_smul, Matrix.smul_mul, ofMatrix_smul,
            RingHom.id_apply, hr] }

/-- The chart intertwines the twist with the action on the Lie algebra. -/
theorem ofMatrix_twist (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (C : SL(2, ℂ)) :
    ofMatrix (twist γ C).1 = adjoint γ (ofMatrix C.1) := by
  have hmap : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (toMatrix (ofMatrix M)).map conj = toMatrix (ofMatrix (M.map conj)) := fun M => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix, map_div₀, Complex.conj_ofNat]
  show _ = ofMatrix _
  rw [twist]
  cases (exists_matrix_smul γ).choose_spec.choose
  · exact ofMatrix_conj (exists_matrix_smul γ).choose C.1
  · rw [cond_true, cond_true, hmap]
    exact ofMatrix_conj (exists_matrix_smul γ).choose (C.1.map conj)

end Sl2

end Canon

end

/-
The pairing of the jets of a frame and its translate.
-/
import Canon.Lemmas.Ptolemy.Hexagon.CubicDensity
import Canon.Lemmas.Ptolemy.Hexagon.Derivative
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Consecutive frames

The pairing of the jets of a family of frames `A` and of its translate `A γ` is the
antisymmetrised term at the end of a segment in the formula of Polyakov and Wiegmann.

## Main results

* `Ptolemy.Jet.traceWedge_matJetAt_mul`.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ptolemy.Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (x u s : E)

/-- The logarithmic derivative of the jets of a family with a given inverse. -/
lemma matDlog_matJetAt_of_isInversePair {F F' : E → Matrix (Fin n) (Fin n) ℂ}
    (hF : Cubic.IsInversePair F F') (i : Fin 2) :
    matDlog (matJetAt x u s F) i = Cubic.rightD F F' (![u, s] i) x := by
  rw [matDlog_matJetAt, Matrix.inv_eq_right_inv (hF.mul_inv x), Cubic.rightD]
  congr 1
  ext a b
  let e : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)
  have h : fderiv ℝ (e ∘ F) x = e.comp (fderiv ℝ F x) := by
    rw [fderiv_comp x e.differentiableAt (hF.differentiableAt x), e.fderiv]
  simpa [e, Function.comp_def] using DFunLike.congr_fun h (![u, s] i)

/-- The pairing of a frame `A` and `A γ`. -/
theorem traceWedge_matJetAt_mul {A A' γ γ' : E → Matrix (Fin n) (Fin n) ℂ}
    (hA : Cubic.IsInversePair A A') (hγ : Cubic.IsInversePair γ γ') :
    traceWedge (matJetAt x u s A) (matJetAt x u s fun y => A y * γ y) =
      (Cubic.leftD A A' u x * Cubic.rightD γ γ' s x).trace -
        (Cubic.leftD A A' s x * Cubic.rightD γ γ' u x).trace := by
  have hmul : ∀ v, Cubic.rightD (fun y => A y * γ y) (fun y => γ' y * A' y) v x =
      Cubic.rightD A A' v x + A x * Cubic.rightD γ γ' v x * A' x := fun v => by
    rw [Cubic.rightD, Cubic.fderiv_mul_apply (hA.differentiableAt x) (hγ.differentiableAt x),
      Cubic.rightD, Cubic.rightD, add_mul, add_comm]
    congr 1
    · simp only [mul_assoc]
      rw [← mul_assoc (γ x), hγ.mul_inv, one_mul]
    · simp only [mul_assoc]
  have hcyc : ∀ v w, (Cubic.rightD A A' v x * (A x * Cubic.rightD γ γ' w x * A' x)).trace =
      (Cubic.leftD A A' v x * Cubic.rightD γ γ' w x).trace := fun v w => by
    rw [Cubic.leftD, Cubic.rightD]
    simp only [mul_assoc]
    rw [← mul_assoc (A' x) (A x), hA.inv_mul, one_mul, trace_mul_comm (A' x)]
    simp only [mul_assoc]
  simp only [traceWedge, matDlog_matJetAt_of_isInversePair x u s hA,
    matDlog_matJetAt_of_isInversePair x u s (hA.mul hγ), hmul, mul_add, trace_add, hcyc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [trace_mul_comm (Cubic.rightD A A' u x) (Cubic.rightD A A' s x)]
  ring

end Ptolemy.Jet

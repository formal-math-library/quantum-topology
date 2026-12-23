import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Power series in the adjoint action for the affine group of the line

The Lie algebra of the affine group of the line has a basis `a`, `b` with `⁅a, b⁆ = b`. The
determinant of a power series in the adjoint action of `x a + y b` depends on `x` alone.

## Main results

* `Published3.AffineAdjoint.exists_basis`: the Lie algebra exists.
* `Published3.AffineAdjoint.det_tsum_ad`: the determinant.
-/

namespace Published3.AffineAdjoint

/-- There is a Lie algebra with a basis `a`, `b` such that `⁅a, b⁆ = b`. -/
theorem exists_basis : ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L)
    (b : Module.Basis (Fin 2) ℝ L), ⁅b 0, b 1⁆ = b 1 := by
  let _ : LieRing (Fin 2 → ℝ) :=
    { bracket := fun x y => ![0, x 0 * y 1 - x 1 * y 0]
      add_lie := fun x y z => by ext i; fin_cases i <;> simp; ring
      lie_add := fun x y z => by ext i; fin_cases i <;> simp; ring
      lie_self := fun x => by ext i; fin_cases i <;> simp; ring
      leibniz_lie := fun x y z => by ext i; fin_cases i <;> simp; ring }
  have h (x y : Fin 2 → ℝ) : ⁅x, y⁆ = ![0, x 0 * y 1 - x 1 * y 0] := rfl
  let _ : LieAlgebra ℝ (Fin 2 → ℝ) :=
    { lie_smul := fun t x y => by ext i; fin_cases i <;> simp [h]; ring }
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, Pi.basisFun ℝ (Fin 2), ?_⟩
  ext i
  fin_cases i <;> simp [h]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {b : Module.Basis (Fin 2) ℝ L}

/-- The matrix of the adjoint action. -/
theorem toMatrix_ad (hb : ⁅b 0, b 1⁆ = b 1) (x : Fin 2 → ℝ) :
    LinearMap.toMatrix b b (LieAlgebra.ad ℝ L (∑ i, x i • b i)) = !![0, 0; -x 1, x 0] := by
  have hb' : ⁅b 1, b 0⁆ = -b 1 := by rw [← lie_skew, hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, Fin.sum_univ_two, hb, hb']

/-- The determinant of a power series in the adjoint action. -/
theorem det_tsum_ad (hb : ⁅b 0, b 1⁆ = b 1) (x : Fin 2 → ℝ) {c : ℕ → ℝ} {s : ℝ}
    (hs : HasSum (fun n => c (n + 1) * x 0 ^ n) s) :
    (∑' n : ℕ, c n • LinearMap.toMatrix b b (LieAlgebra.ad ℝ L (∑ i, x i • b i)) ^ n).det =
      c 0 * (c 0 + x 0 * s) := by
  rw [toMatrix_ad hb]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -x 1, x 0] with hM
  have hpow (n : ℕ) : M ^ (n + 1) = x 0 ^ n • M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, smul_mul_assoc, pow_succ, mul_smul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hM, Matrix.mul_apply, Fin.sum_univ_two]
  have h : HasSum (fun n => c n • M ^ n) (s • M + c 0 • 1) := by
    have h1 : HasSum (fun n => c (n + 1) • M ^ (n + 1)) (s • M) := by
      simpa only [hpow, smul_smul] using hs.smul_const M
    simpa using (hasSum_nat_add_iff (f := fun n => c n • M ^ n) 1).1 h1
  rw [h.tsum_eq, Matrix.det_fin_two]
  simp only [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  ring

end Published3.AffineAdjoint

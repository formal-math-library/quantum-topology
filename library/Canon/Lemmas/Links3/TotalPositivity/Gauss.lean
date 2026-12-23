/-
The Gaussian kernel: totally positive matrices close to the identity.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-!
# The Gaussian kernel

The matrix with the entries `exp (-s (i - j)²)` is totally positive for `s > 0`, because its minors
on consecutive columns are Vandermonde determinants up to positive factors; for large `s` it is
close to the identity.

* `Published3.TotalPositivity.gauss`: the matrix.
* `Published3.TotalPositivity.isTotallyPositive_gauss`, `Published3.TotalPositivity.tendsto_gauss`.
-/

open Matrix Filter Topology

namespace Published3.TotalPositivity

variable {m : ℕ}

/-- The Gaussian kernel `exp (-s (i - j)²)`. -/
noncomputable def gauss (m : ℕ) (s : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => Real.exp (-s * ((i : ℝ) - j) ^ 2)

/-- The Gaussian kernel is totally positive. -/
theorem isTotallyPositive_gauss {s : ℝ} (hs : 0 < s) : (gauss m s).IsTotallyPositive := by
  refine GarsideBaxter.isTotallyPositive_of_consecutive fun k r c a hr hc => ?_
  -- the Vandermonde matrix of the numbers `exp (2 s r i)`
  let v : Fin k → ℝ := fun i => Real.exp (2 * s * (r i : ℝ))
  have hv : StrictMono v := fun i j hij => by
    refine Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left ?_ (by positivity))
    exact_mod_cast hr hij
  have h : (gauss m s).submatrix r c = Matrix.diagonal (fun i =>
      Real.exp (-s * (r i : ℝ) ^ 2 + 2 * s * (r i : ℝ) * a)) * vandermonde v *
        Matrix.diagonal fun j => Real.exp (-s * (c j : ℝ) ^ 2) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, vandermonde_apply, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add]
    simp only [gauss, submatrix_apply, of_apply]
    congr 1
    have h1 : (c j : ℝ) = a + (j : ℕ) := by exact_mod_cast hc j
    rw [h1]
    ring
  rw [h, det_mul, det_mul, det_diagonal, det_diagonal, det_vandermonde]
  refine mul_pos (mul_pos (Finset.prod_pos fun i _ => Real.exp_pos _)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.2 (hv ?_)))
    (Finset.prod_pos fun j _ => Real.exp_pos _)
  exact Finset.mem_Ioi.1 hj

/-- The Gaussian kernel tends to the identity. -/
theorem tendsto_gauss (m : ℕ) : Tendsto (gauss m) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp [gauss]
  · rw [Matrix.one_apply_ne hij]
    have h : (0 : ℝ) < ((i : ℝ) - j) ^ 2 := by
      refine sq_pos_of_ne_zero (sub_ne_zero.2 fun h => hij (Fin.ext ?_))
      exact_mod_cast h
    refine Real.tendsto_exp_atBot.comp ?_
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h)

end Published3.TotalPositivity

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Field
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The weighted norm through the transfer matrices

Let `γ`, `γ'` be biunitary connections from `K` to `L`, with transfer matrices `T`, `T'` of `n`
cells.  A matrix `X` on the pairs of a path of `K` and a vertical edge out of its end gives the
matrix `T' X T⋆` on the pairs of a vertical edge and a path of `L`.  The Hilbert-Schmidt norm of
`T' X T⋆`, weighted by the Perron-Frobenius weight of the end of the path of `L` in the column,
is the Hilbert-Schmidt norm of `X`, weighted by the weight of the lower end of the vertical edge
in the column: a transfer matrix has a non-zero entry only where the vertical edge ends at the
end of the path of `L`, and `T⋆ T`, `T'⋆ T'` are the projections onto the pairs of a path of
`K` and a vertical edge out of its end.

## Main statements

* `Subfactor.Connection.conjTranspose_ampMat_mul_diagonal`: the transfer matrix carries the
  weights of the ends of the paths of `L` to the weights of the lower ends of the vertical edges.
* `Subfactor.Connection.sum_μ_mul_normSq_ampMat_mul`: the weighted norm of `T' X T⋆`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L} {n : ℕ}

/-- The weighted Hilbert-Schmidt norm of a rectangular complex matrix `A`, with the weight `w` on
the columns, is the trace of `A D A⋆` for the diagonal matrix `D` of the weights. -/
theorem ofReal_sum_mul_normSq_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) (A : Matrix ι κ ℂ) :
    ((∑ i, ∑ j, w j * Complex.normSq (A i j) : ℝ) : ℂ) =
      Matrix.trace (A * Matrix.diagonal (fun j => (w j : ℂ)) * Aᴴ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul, ← Complex.mul_conj,
    Complex.star_def]
  ring

/-- The adjoint of the transfer matrix carries the weights of the ends of the paths of `L` to
the weights of the lower ends of the vertical edges: an entry of the transfer matrix vanishes
unless the vertical edge ends at the end of the path of `L`. -/
theorem conjTranspose_ampMat_mul_diagonal (γ : Connection K L) (n : ℕ) (w : L.V → ℂ) :
    (γ.ampMat n)ᴴ * Matrix.diagonal (fun q : γ.E × L.Path n => w q.2.last) =
      Matrix.diagonal (fun p : K.Path n × γ.E => w (γ.t p.2)) * (γ.ampMat n)ᴴ := by
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, ampMat_apply]
  by_cases h : γ.t p.2 = q.2.last
  · rw [h, mul_comm]
  · rw [γ.amp_eq_zero_of_t_ne h, star_zero, zero_mul, mul_zero]

/-- The weighted Hilbert-Schmidt norm of `T' X T⋆`. -/
theorem sum_μ_mul_normSq_ampMat_mul {X : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ}
    (hX : γ'.endSupp n * X * γ.endSupp n = X) :
    ∑ q : γ'.E × L.Path n, ∑ q' : γ.E × L.Path n,
        L.μ q'.2.last * Complex.normSq ((γ'.ampMat n * X * (γ.ampMat n)ᴴ) q q') =
      ∑ p : K.Path n × γ'.E, ∑ p' : K.Path n × γ.E,
        L.μ (γ.t p'.2) * Complex.normSq (X p p') := by
  apply Complex.ofReal_injective
  rw [ofReal_sum_mul_normSq_eq_trace (fun q' : γ.E × L.Path n => L.μ q'.2.last),
    ofReal_sum_mul_normSq_eq_trace (fun p' : K.Path n × γ.E => L.μ (γ.t p'.2))]
  set D' : Matrix (K.Path n × γ.E) (K.Path n × γ.E) ℂ :=
    Matrix.diagonal (fun p' : K.Path n × γ.E => ((L.μ (γ.t p'.2) : ℝ) : ℂ)) with hD'
  have hcomm : D' * γ.endSupp n = γ.endSupp n * D' := by
    rw [hD', endSupp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun p => mul_comm _ _)
  have h1 : γ'.ampMat n * X * (γ.ampMat n)ᴴ *
      Matrix.diagonal (fun q' : γ.E × L.Path n => ((L.μ q'.2.last : ℝ) : ℂ)) *
        (γ'.ampMat n * X * (γ.ampMat n)ᴴ)ᴴ =
      γ'.ampMat n * (X * D' * γ.endSupp n * Xᴴ) * (γ'.ampMat n)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (γ'.ampMat n * X) (γ.ampMat n)ᴴ,
      conjTranspose_ampMat_mul_diagonal γ n fun v => ((L.μ v : ℝ) : ℂ)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (γ.ampMat n)ᴴ (γ.ampMat n), conjTranspose_ampMat_mul_ampMat]
  rw [h1, Matrix.trace_mul_cycle, conjTranspose_ampMat_mul_ampMat]
  congr 1
  calc γ'.endSupp n * (X * D' * γ.endSupp n * Xᴴ)
      = γ'.endSupp n * X * (D' * γ.endSupp n) * Xᴴ := by simp only [Matrix.mul_assoc]
    _ = γ'.endSupp n * X * γ.endSupp n * D' * Xᴴ := by
        rw [hcomm]
        simp only [Matrix.mul_assoc]
    _ = X * D' * Xᴴ := by rw [hX]

end Connection

end Subfactor

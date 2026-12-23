/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Field
import Canon.Lemmas.Subfactor.Connection.Step

/-!
# The inclusion into the next level, seen on the upper graph

Let `γ`, `γ'` be biunitary connections from `K` to `L`, with transfer matrices `T`, `T'` of `n`
cells.  A matrix `X` on the pairs of a path of `K` and a vertical edge out of its end gives the
matrix `T' X T⋆` on the pairs of a vertical edge and a path of `L`.  Its inclusion into the level
`n + 1` is again of this form, for the step of `X` (`Subfactor.Connection.inclMat_ampMat_mul`),
and the step of a matrix lives on the pairs of a path and a vertical edge out of its end
(`Subfactor.Connection.endSupp_mul_stepMat_mul_endSupp`).
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L} {n : ℕ}

/-- The adjoint of the transfer matrix lives on the pairs of a vertical edge and a path of `L`
from its lower end. -/
theorem conjTranspose_ampMat_mul_startSupp (γ : Connection K L) (n : ℕ) :
    (γ.ampMat n)ᴴ * γ.startSupp n = (γ.ampMat n)ᴴ := by
  conv_rhs => rw [← γ.startSupp_mul_ampMat n, conjTranspose_mul, conjTranspose_startSupp]

/-- The inclusion into the next level of a matrix on the pairs of a vertical edge and a path of
`L` from its lower end is again such a matrix. -/
theorem startSupp_mul_inclMat_mul_startSupp {Y : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ}
    (hY : γ'.startSupp n * Y * γ.startSupp n = Y) :
    γ'.startSupp (n + 1) * L.inclMat Y * γ.startSupp (n + 1) = L.inclMat Y := by
  ext q q'
  rw [startSupp, startSupp, Matrix.mul_diagonal, Matrix.diagonal_mul, StringGraph.inclMat_apply]
  by_cases hl : q.2.last = q'.2.last
  · have h := congrFun (congrFun hY (q.1, q.2.init)) (q'.1, q'.2.init)
    rw [startSupp, startSupp, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    simp only [StringGraph.Path.init_apply_zero] at h
    rw [if_pos hl]
    exact h
  · rw [if_neg hl, mul_zero, zero_mul]

/-- The inclusion into the next level of `T' X T⋆` is `T' (step X) T⋆`. -/
theorem inclMat_ampMat_mul {X : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ}
    (hX : γ'.endSupp n * X * γ.endSupp n = X) :
    L.inclMat (γ'.ampMat n * X * (γ.ampMat n)ᴴ) =
      γ'.ampMat (n + 1) * stepMat X * (γ.ampMat (n + 1))ᴴ := by
  have hY : γ'.startSupp n * (γ'.ampMat n * X * (γ.ampMat n)ᴴ) * γ.startSupp n =
      γ'.ampMat n * X * (γ.ampMat n)ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, startSupp_mul_ampMat, Matrix.mul_assoc,
      conjTranspose_ampMat_mul_startSupp]
  have hstep : (γ'.ampMat (n + 1))ᴴ * L.inclMat (γ'.ampMat n * X * (γ.ampMat n)ᴴ) *
      γ.ampMat (n + 1) = stepMat X := by
    rw [conjTranspose_ampMat_mul_inclMat_mul_ampMat]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_ampMat_mul_ampMat, Matrix.mul_assoc,
      conjTranspose_ampMat_mul_ampMat, hX]
  calc L.inclMat (γ'.ampMat n * X * (γ.ampMat n)ᴴ)
      = γ'.ampMat (n + 1) * (γ'.ampMat (n + 1))ᴴ * L.inclMat (γ'.ampMat n * X * (γ.ampMat n)ᴴ) *
          (γ.ampMat (n + 1) * (γ.ampMat (n + 1))ᴴ) := by
        rw [ampMat_mul_conjTranspose_ampMat, ampMat_mul_conjTranspose_ampMat,
          startSupp_mul_inclMat_mul_startSupp hY]
    _ = γ'.ampMat (n + 1) * ((γ'.ampMat (n + 1))ᴴ * L.inclMat (γ'.ampMat n * X * (γ.ampMat n)ᴴ) *
          γ.ampMat (n + 1)) * (γ.ampMat (n + 1))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = γ'.ampMat (n + 1) * stepMat X * (γ.ampMat (n + 1))ᴴ := by rw [hstep]

/-- The step of a matrix lives on the pairs of a path of `K` and a vertical edge out of its
end. -/
theorem endSupp_mul_stepMat_mul_endSupp (X : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ) :
    γ'.endSupp (n + 1) * stepMat X * γ.endSupp (n + 1) = stepMat X := by
  ext p p'
  rw [endSupp, endSupp, Matrix.mul_diagonal, Matrix.diagonal_mul, stepMat_apply]
  by_cases hc : γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p'.1.last ∧ γ'.t p.2 = γ.t p'.2
  · rw [if_pos hc, if_pos hc.1, if_pos hc.2.1, one_mul, mul_one]
  · rw [if_neg hc, mul_zero, zero_mul]

end Connection

end Subfactor

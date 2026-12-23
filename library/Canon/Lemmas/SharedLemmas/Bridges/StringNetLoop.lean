import Canon.Lemmas.YangLeeNet.Model

/-!
# The matrix of a loop on a string net and the official loop operator

The proof that the Yang-Lee string nets are gapped and not Hermitian works with the matrix
`YangLeeNet.entryMatrix` of a loop `τ` around a face of the honeycomb torus of `a × b` cells, over
any commutative ring with a root of `s⁴ = s² + 1`. The official notion is the operator
`YangLee.StringNet.loopOperator` of a loop with either label on the torus of `L × L` cells, for
any complex `s`. They agree wherever both are declared: for loops `τ` on square tori with `L ≠ 1`
and the complex roots of `s⁴ = s² + 1`.

## Main results

* `SharedLemmas.loopOperator_true_eq_toEuclideanLin`: the operator of a loop `τ` is that of the
  matrix.
* `SharedLemmas.entryMatrix_apply_eq_loopOperator`: the entries of the matrix are the matrix elements
  of the operator.
-/

namespace SharedLemmas

open YangLee YangLeeNet

variable {L : ℕ} [NeZero L] {s : ℂ}

/-- For every complex root `s` of `s⁴ = s² + 1` the official operator of a loop `τ` is the operator
of the matrix of that loop, up to the identification of the admissible labellings, which keeps the
label of every edge. -/
theorem loopOperator_true_eq_toEuclideanLin (hs : s ^ 4 = s ^ 2 + 1) (hL : L ≠ 1)
    (f : ZMod L × ZMod L) :
    StringNet.loopOperator s true f = Matrix.toEuclideanLin ((entryMatrix ⟨s, hs⟩ hL hL f).submatrix
      (admissibleEquiv L).symm (admissibleEquiv L).symm) := by
  rw [← transport_eq_toEuclideanLin]
  exact loopOperator_eq ⟨s, hs⟩ hL true f

/-- The entry of the matrix of a loop at two admissible labellings is the matrix element of the
official operator between the basis vectors of these labellings. -/
theorem entryMatrix_apply_eq_loopOperator (p : Param ℂ) (hL : L ≠ 1) (f : ZMod L × ZMod L)
    (c' c : {c : TorusEdge L L → Bool // IsAdmissible c}) :
    entryMatrix p hL hL f c' c = StringNet.loopOperator p.s true f
      (EuclideanSpace.single (admissibleEquiv L c) 1) (admissibleEquiv L c') := by
  rw [loopOperator_true_eq_toEuclideanLin p.s_pow_four hL, Matrix.toLpLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one]
  simp

end SharedLemmas

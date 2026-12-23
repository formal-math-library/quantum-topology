import Canon.Lemmas.KazhdanWenzl.WordPathEigen
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.VerlindeSL.PathJucysMurphy

/-!
# The last Jucys–Murphy element on the summand of a regular tableau

On the words in `n` letters, `t = q ^ 2`:

* `VerlindeSL.heckeEnd_pathJm_comp_pathIdem`, `VerlindeSL.heckeEnd_jmMul_comp_pathIdem`: on the
  summand of a regular tableau with `m + 1` cells the last additive Jucys–Murphy element acts by
  the quantum integer `[c]` of the content `c` of the last cell, and the multiplicative one by
  `t ^ m * t ^ c`.
* `VerlindeSL.pathIdem_eq_heckeEnd_comp_wordWhisker`,
  `VerlindeSL.pathIdem_eq_wordWhisker_comp_heckeEnd`: the summand of a tableau is the summand of
  its truncation tensored with the vector comodule, cut by the Lagrange polynomial of the last
  cell at the last Jucys–Murphy element, in either order.
* `VerlindeSL.aeval_jmMul_eq_pathJm`: the additive element as a polynomial in the multiplicative
  one.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The eigenvalue of the last additive Jucys–Murphy element on the summand of a regular
tableau: the quantum integer of the content of the last cell. -/
theorem heckeEnd_pathJm_comp_pathIdem {m : ℕ} {U : Std (m + 1)} (hU : IsRegular (q ^ 2) n U) :
    OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m) ≫ OqSL.pathIdem q n (m + 1) U =
      qnum (q ^ 2) (U.content (Fin.last m)) • OqSL.pathIdem q n (m + 1) U := by
  have h := OqSL.pathElt_mul_pathJm_heckeEnd q n hU (Nat.lt_succ_self m)
  rw [map_mul] at h
  exact h

/-- An eigenvalue `c` of the last additive Jucys–Murphy element gives the eigenvalue
`t ^ m (1 + (t - 1) c)` of the multiplicative one, `t = q ^ 2`. -/
theorem heckeEnd_jmMul_comp_of_pathJm {m : ℕ} {w : End (OqSL.wordComodule q n (m + 1))} {c : ℂ}
    (h : OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m) ≫ w = c • w) :
    OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫ w =
      (((q : ℂ) ^ 2) ^ m * (1 + ((q : ℂ) ^ 2 - 1) * c)) • w := by
  have h' : w * OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m) = c • w := h
  change w * OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) = _
  rw [OqSL.jmMul_eq_pathJm, map_smul, map_add, map_one, map_smul, mul_smul_comm, mul_add,
    mul_one, mul_smul_comm, h']
  module

/-- **The eigenvalue of the last multiplicative Jucys–Murphy element on the summand of a regular
tableau** with `m + 1` cells: `t ^ m * t ^ c` for the content `c` of the last cell,
`t = q ^ 2`. -/
theorem heckeEnd_jmMul_comp_pathIdem {m : ℕ} {U : Std (m + 1)} (hU : IsRegular (q ^ 2) n U) :
    OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
        OqSL.pathIdem q n (m + 1) U =
      (((q : ℂ) ^ 2) ^ m * zp (q ^ 2) (U.content (Fin.last m))) • OqSL.pathIdem q n (m + 1) U := by
  rw [heckeEnd_jmMul_comp_of_pathJm (heckeEnd_pathJm_comp_pathIdem hU)]
  have h := sub_one_mul_qnum (q ^ 2) (U.content (Fin.last m))
  rw [Units.val_pow_eq_pow_val] at h
  rw [h, add_sub_cancel]

/-- The summand of a tableau is the summand of its truncation tensored with the vector
comodule, cut by the Lagrange polynomial of the last cell at the last Jucys–Murphy element. -/
theorem pathIdem_eq_heckeEnd_comp_wordWhisker {m : ℕ} (U : Std (m + 1)) :
    OqSL.pathIdem q n (m + 1) U =
      OqSL.heckeEnd q n (m + 1) (aeval (OqSL.pathJm q (m + 1) m)
          (lagPoly (q ^ 2) n U.trunc.shape (U.content (Fin.last m)))) ≫
        wordWhisker q n m (OqSL.pathIdem q n m U.trunc) := by
  rw [OqSL.pathIdem, OqSL.pathElt_succ, map_mul, heckeEnd_incl_eq_wordWhisker]
  rfl

/-- The same with the two factors in the other order. -/
theorem pathIdem_eq_wordWhisker_comp_heckeEnd (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {m : ℕ}
    (U : Std (m + 1)) :
    OqSL.pathIdem q n (m + 1) U =
      wordWhisker q n m (OqSL.pathIdem q n m U.trunc) ≫
        OqSL.heckeEnd q n (m + 1) (aeval (OqSL.pathJm q (m + 1) m)
          (lagPoly (q ^ 2) n U.trunc.shape (U.content (Fin.last m)))) := by
  rw [pathIdem_eq_heckeEnd_comp_wordWhisker, wordWhisker_comp_heckeEnd_aeval_pathJm hn hq]

/-- The last additive Jucys–Murphy element as a polynomial in the multiplicative one. -/
theorem aeval_jmMul_eq_pathJm (hq : (q : ℂ) ^ 2 ≠ 1) (m : ℕ) :
    aeval (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)
        (C (((q : ℂ) ^ 2 - 1)⁻¹) * (C ((((q : ℂ) ^ 2) ^ m)⁻¹) * X - 1)) =
      OqSL.pathJm q (m + 1) m := by
  have hq1 : (q : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq
  have hqm : ((q : ℂ) ^ 2) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero q))
  rw [map_mul, map_sub, map_mul, aeval_C, aeval_C, aeval_X, map_one,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul,
    OqSL.jmMul_eq_pathJm, smul_smul, inv_mul_cancel₀ hqm, one_smul, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hq1, one_smul]

end VerlindeSL

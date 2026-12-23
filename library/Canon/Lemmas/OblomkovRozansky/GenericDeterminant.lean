/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The determinant of the generic matrix is irreducible

It is linear in the first entry, with coefficient the generic determinant of one size less, which
does not divide it.  Hence a polynomial in the entries that vanishes on the singular matrices is a
multiple of the determinant.

## Main results

* `Matrix.irreducible_det_mvPolynomialX`.
* `Matrix.det_mvPolynomialX_dvd`.
-/

noncomputable section

open MvPolynomial

namespace Matrix

/-- The determinant of the generic complex matrix is irreducible. -/
theorem irreducible_det_mvPolynomialX :
    ∀ n : ℕ, Irreducible (mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℂ).det
  | 0 => by
    rw [det_fin_one, mvPolynomialX_apply]
    exact (MvPolynomial.X_prime (R := ℂ)).irreducible
  | n + 1 => by
    classical
    set M := mvPolynomialX (Fin (n + 2)) (Fin (n + 2)) ℂ
    set δ := (mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℂ).det
    have hminor : ∀ j : Fin (n + 2), (M.submatrix Fin.succ j.succAbove).det =
        rename (Prod.map Fin.succ j.succAbove) δ := fun j => by
      rw [AlgHom.map_det]
      exact congrArg det (Matrix.ext fun k l => by simp [M])
    have hvars : ∀ j : Fin (n + 2),
        ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ∉ (rename (Prod.map Fin.succ j.succAbove) δ).vars :=
      fun j hj => by
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (vars_rename _ _ hj)
        exact Fin.succ_ne_zero v.1 (congrArg Prod.fst hv)
    set a := rename (Prod.map Fin.succ (0 : Fin (n + 2)).succAbove) δ
    set g : MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℂ := ∑ j : Fin (n + 1),
      (-1) ^ (j.succ : ℕ) * X (0, j.succ) * rename (Prod.map Fin.succ j.succ.succAbove) δ
    have hdet : M.det = a * X (0, 0) + g := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp only [hminor]
      simp [M, a, g, mul_comm]
    have hirr : Irreducible δ := irreducible_det_mvPolynomialX n
    have ha : Irreducible a := by
      let f : Fin (n + 1) × Fin (n + 1) → Fin (n + 2) × Fin (n + 2) :=
        Prod.map Fin.succ (0 : Fin (n + 2)).succAbove
      have hf : Function.Injective f :=
        (Fin.succ_injective _).prodMap Fin.succAbove_right_injective
      have h := (prime_rename_iff (Set.range f)).2
        ((MulEquiv.prime_iff (renameEquiv ℂ (Equiv.ofInjective f hf)).toMulEquiv).2 hirr.prime)
      rw [show (renameEquiv ℂ (Equiv.ofInjective f hf)).toMulEquiv δ =
        rename (Equiv.ofInjective f hf) δ from rfl, rename_rename] at h
      exact h.irreducible
    have hg : ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ∉ g.vars := fun h => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h)
      rcases Finset.mem_union.1 (vars_mul _ _ hj) with hj | hj
      · rcases Finset.mem_union.1 (vars_mul _ _ hj) with hj | hj
        · have := vars_pow _ _ hj
          simp at this
        · rw [vars_X] at hj
          exact (Fin.succ_ne_zero j) (congrArg Prod.snd (Finset.mem_singleton.1 hj)).symm
      · exact hvars _ hj
    rw [hdet]
    refine irreducible_mul_X_add a g _ ha.ne_zero (hvars 0) hg
      (ha.isRelPrime_iff_not_dvd.2 fun ⟨q, hq⟩ => ?_)
    let P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).submatrix (Equiv.swap 0 1) id
    have heval : ∀ N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ,
        eval (fun v => N v.1 v.2) M.det = N.det := fun N => by
      rw [RingHom.map_det]
      exact congrArg det (mvPolynomialX_mapMatrix_eval N)
    have hzero : eval (fun v => P v.1 v.2) a = 0 := by
      rw [show eval (fun v => P v.1 v.2) a =
          (P.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det by
        rw [eval_rename, RingHom.map_det]
        exact congrArg det (Matrix.ext fun k l => by simp)]
      refine det_eq_zero_of_row_eq_zero 0 fun l => ?_
      simp [P, Fin.succ_zero_eq_one, (Fin.succ_ne_zero l).symm]
    have h := heval P
    rw [hdet, map_add, map_mul, hq, map_mul, hzero] at h
    simp [P, Matrix.det_permute] at h

/-- A polynomial in the entries that vanishes on the singular matrices is a multiple of the
determinant. -/
theorem det_mvPolynomialX_dvd {n : ℕ} {p : MvPolynomial (Fin n × Fin n) ℂ}
    (h : ∀ N : Matrix (Fin n) (Fin n) ℂ, N.det = 0 → eval (fun v => N v.1 v.2) p = 0) :
    (mvPolynomialX (Fin n) (Fin n) ℂ).det ∣ p := by
  cases n with
  | zero => rw [det_fin_zero]; exact one_dvd p
  | succ n =>
    have hprime := (irreducible_det_mvPolynomialX n).prime
    have := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
    rw [← Ideal.mem_span_singleton, ← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)
      (Ideal.span {(mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℂ).det})]
    refine mem_vanishingIdeal_iff.2 fun x hx => ?_
    rw [zeroLocus_span, Set.mem_ofPred_eq] at hx
    have h0 := hx _ rfl
    rw [aeval_eq_eval, RingHom.map_det] at h0
    exact h (Matrix.of fun i j => x (i, j))
      (Eq.trans (congrArg det (Matrix.ext fun i j => by simp)) h0)

end Matrix

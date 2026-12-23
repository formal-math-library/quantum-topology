/-
Operators on the free abelian group on the permutations which satisfy the nilCoxeter relations.
-/
import Canon.Lemmas.Garside.Inversion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The nilCoxeter operators on the free abelian group on the permutations

For `i : Fin m` let `T_i` be the endomorphism of the free abelian group on the permutations of
`Fin (m + 1)` which sends the basis vector of `v` to the basis vector of `v * s_i` when
`v i < v (i + 1)`, that is, when `v * s_i` has one more inversion than `v`, and to `0` otherwise.
These operators satisfy the nilCoxeter relations, and the product of the operators along a
reduced word of `w` sends the basis vector of the identity to the basis vector of `w⁻¹`.

* `NilCoxeter.ascentOp`: the operators `T_i`.
* `NilCoxeter.ascentOp_mul_self`, `NilCoxeter.ascentOp_braid`, `NilCoxeter.ascentOp_comm`: the
  relations.
* `NilCoxeter.prod_ascentOp_single_one`: the product along a reduced word.
-/

noncomputable section

open Garside.Perm

namespace NilCoxeter

variable {m : ℕ}

/-- The operator `T_i` on the free abelian group on the permutations of `Fin (m + 1)`: it sends
the basis vector of `v` to that of `v * s_i` if `v i < v (i + 1)`, and to `0` otherwise. -/
def ascentOp (i : Fin m) : Module.End ℤ (Equiv.Perm (Fin (m + 1)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun v : Equiv.Perm (Fin (m + 1)) =>
    if v i.castSucc < v i.succ then Finsupp.single (v * adjSwap i) (1 : ℤ) else 0

/-- The value of `T_i` on a basis vector. -/
theorem ascentOp_single (i : Fin m) (v : Equiv.Perm (Fin (m + 1))) :
    ascentOp i (Finsupp.single v 1) =
      if v i.castSucc < v i.succ then Finsupp.single (v * adjSwap i) (1 : ℤ) else 0 := by
  rw [ascentOp, Finsupp.linearCombination_single, one_smul]

/-- The value of `T_i` on the basis vector of `v` when `v i < v (i + 1)`. -/
theorem ascentOp_single_of_lt {i : Fin m} {v : Equiv.Perm (Fin (m + 1))}
    (h : v i.castSucc < v i.succ) :
    ascentOp i (Finsupp.single v 1) = Finsupp.single (v * adjSwap i) 1 := by
  rw [ascentOp_single, if_pos h]

/-- The value of `T_i` on the basis vector of `v` when `v (i + 1) < v i`. -/
theorem ascentOp_single_of_not_lt {i : Fin m} {v : Equiv.Perm (Fin (m + 1))}
    (h : ¬ v i.castSucc < v i.succ) : ascentOp i (Finsupp.single v 1) = 0 := by
  rw [ascentOp_single, if_neg h]

/-- Two endomorphisms of the free abelian group on a type agree when they agree on the basis
vectors. -/
theorem end_ext {α : Type*} {f g : Module.End ℤ (α →₀ ℤ)}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  refine Finsupp.lhom_ext fun a b => ?_
  rw [← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h]

/-- The square of `T_i` is zero. -/
theorem ascentOp_mul_self (i : Fin m) : ascentOp i * ascentOp i = 0 := by
  refine end_ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  by_cases h : v i.castSucc < v i.succ
  · rw [ascentOp_single_of_lt h, ascentOp_single_of_not_lt]
    simpa using h.le
  · rw [ascentOp_single_of_not_lt h, map_zero]

/-- The operators `T_i` and `T_j` commute when `i + 2 ≤ j`. -/
theorem ascentOp_comm {i j : Fin m} (h : (i : ℕ) + 2 ≤ j) :
    ascentOp i * ascentOp j = ascentOp j * ascentOp i := by
  have hj1 : adjSwap j i.castSucc = i.castSucc :=
    adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  have hj2 : adjSwap j i.succ = i.succ := adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  have hi1 : adjSwap i j.castSucc = j.castSucc :=
    adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  have hi2 : adjSwap i j.succ = j.succ := adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  refine end_ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases hvi : v i.castSucc < v i.succ <;> by_cases hvj : v j.castSucc < v j.succ
  · rw [ascentOp_single_of_lt hvj, ascentOp_single_of_lt hvi, ascentOp_single_of_lt,
      ascentOp_single_of_lt, mul_assoc, mul_assoc, adjSwap_comm h]
    · simpa [hi1, hi2] using hvj
    · simpa [hj1, hj2] using hvi
  · rw [ascentOp_single_of_not_lt hvj, ascentOp_single_of_lt hvi, map_zero,
      ascentOp_single_of_not_lt]
    simpa [hi1, hi2] using hvj
  · rw [ascentOp_single_of_lt hvj, ascentOp_single_of_not_lt hvi, map_zero,
      ascentOp_single_of_not_lt]
    simpa [hj1, hj2] using hvi
  · rw [ascentOp_single_of_not_lt hvj, ascentOp_single_of_not_lt hvi, map_zero, map_zero]

/-- The operators `T_i` and `T_{i+1}` satisfy the braid relation. -/
theorem ascentOp_braid {i j : Fin m} (h : (i : ℕ) + 1 = j) :
    ascentOp i * ascentOp j * ascentOp i = ascentOp j * ascentOp i * ascentOp j := by
  have hb : j.castSucc = i.succ := by simp [Fin.ext_iff, h]
  have hj : adjSwap j i.castSucc = i.castSucc :=
    adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  have hi : adjSwap i j.succ = j.succ := adjSwap_apply_of_ne (by simp; omega) (by simp; omega)
  have hj' : adjSwap j i.succ = j.succ := by rw [← hb, adjSwap_castSucc]
  have hjs : adjSwap j j.succ = i.succ := by rw [adjSwap_succ, hb]
  refine end_ext fun v => ?_
  simp only [Module.End.mul_apply]
  have hl : ascentOp i (ascentOp j (ascentOp i (Finsupp.single v 1))) =
      if v i.castSucc < v i.succ ∧ v i.castSucc < v j.succ ∧ v i.succ < v j.succ then
        Finsupp.single (v * adjSwap i * adjSwap j * adjSwap i) 1 else 0 := by
    by_cases h1 : v i.castSucc < v i.succ
    · rw [ascentOp_single_of_lt h1]
      by_cases h3 : v i.castSucc < v j.succ
      · have e1 : (v * adjSwap i) j.castSucc < (v * adjSwap i) j.succ := by
          simpa [hb, hi] using h3
        rw [ascentOp_single_of_lt e1]
        by_cases h2 : v i.succ < v j.succ
        · have e2 : (v * adjSwap i * adjSwap j) i.castSucc <
              (v * adjSwap i * adjSwap j) i.succ := by simpa [hj, hj', hi] using h2
          rw [ascentOp_single_of_lt e2, if_pos ⟨h1, h3, h2⟩]
        · have e2 : ¬ (v * adjSwap i * adjSwap j) i.castSucc <
              (v * adjSwap i * adjSwap j) i.succ := by simpa [hj, hj', hi] using h2
          rw [ascentOp_single_of_not_lt e2, if_neg fun hc => h2 hc.2.2]
      · have e1 : ¬ (v * adjSwap i) j.castSucc < (v * adjSwap i) j.succ := by
          simpa [hb, hi] using h3
        rw [ascentOp_single_of_not_lt e1, map_zero, if_neg fun hc => h3 hc.2.1]
    · rw [ascentOp_single_of_not_lt h1, map_zero, map_zero, if_neg fun hc => h1 hc.1]
  have hr : ascentOp j (ascentOp i (ascentOp j (Finsupp.single v 1))) =
      if v i.castSucc < v i.succ ∧ v i.castSucc < v j.succ ∧ v i.succ < v j.succ then
        Finsupp.single (v * adjSwap j * adjSwap i * adjSwap j) 1 else 0 := by
    by_cases h2 : v i.succ < v j.succ
    · have e0 : v j.castSucc < v j.succ := by simpa [hb] using h2
      rw [ascentOp_single_of_lt e0]
      by_cases h3 : v i.castSucc < v j.succ
      · have e1 : (v * adjSwap j) i.castSucc < (v * adjSwap j) i.succ := by
          simpa [hj, hj'] using h3
        rw [ascentOp_single_of_lt e1]
        by_cases h1 : v i.castSucc < v i.succ
        · have e2 : (v * adjSwap j * adjSwap i) j.castSucc <
              (v * adjSwap j * adjSwap i) j.succ := by simpa [hb, hi, hj, hjs] using h1
          rw [ascentOp_single_of_lt e2, if_pos ⟨h1, h3, h2⟩]
        · have e2 : ¬ (v * adjSwap j * adjSwap i) j.castSucc <
              (v * adjSwap j * adjSwap i) j.succ := by simpa [hb, hi, hj, hjs] using h1
          rw [ascentOp_single_of_not_lt e2, if_neg fun hc => h1 hc.1]
      · have e1 : ¬ (v * adjSwap j) i.castSucc < (v * adjSwap j) i.succ := by
          simpa [hj, hj'] using h3
        rw [ascentOp_single_of_not_lt e1, map_zero, if_neg fun hc => h3 hc.2.1]
    · have e0 : ¬ v j.castSucc < v j.succ := by simpa [hb] using h2
      rw [ascentOp_single_of_not_lt e0, map_zero, map_zero, if_neg fun hc => h2 hc.2.2]
  rw [hl, hr, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (adjSwap i),
    ← mul_assoc (adjSwap j), adjSwap_braid h]

/-- The product of the operators along a reduced word `w` sends the basis vector of the identity
to the basis vector of the inverse of the permutation of `w`. -/
theorem prod_ascentOp_single_one {w : List (Fin m)} (hw : IsReduced w) :
    (w.map ascentOp).prod (Finsupp.single 1 1) = Finsupp.single (wordPerm w)⁻¹ 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hd := hw.descent_of_cons
    rw [wordPerm_cons, mul_inv_rev, adjSwap_inv] at hd
    have hlt : (wordPerm w)⁻¹ i.castSucc < (wordPerm w)⁻¹ i.succ := by simpa using hd
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hw.of_cons,
      ascentOp_single_of_lt hlt, wordPerm_cons, mul_inv_rev, adjSwap_inv]

end NilCoxeter

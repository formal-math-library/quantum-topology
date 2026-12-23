/-
The representations `V_n` separate the elements of the h-adic quantum group of rank one.
-/
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.Hadic.Basic

/-!
# The representations `V_n` separate the elements of `U_h` of rank one

Let `U` be the `h`-adic quantum group of rank one and `V_n` its representation of rank `n + 1`,
with basis `e_0, …, e_n`.  A member `F^(a) K_a H^κ E^(c)` of the PBW family kills `e_j` for
`j < c` and sends `e_c` to a multiple of `e_a`, by a scalar that is, modulo `h`, a nonzero
multiple of `(d n)^κ`.  Since the PBW family spans `U` modulo `h`, an element that acts by zero
in every `V_n` is divisible by `h`, and then it is zero, as `U` is torsion free and separated.

## Main results

* `QuantumGroup.UhB.stdEnd_pbwFamily_stdVec_self`: the action of a member of the PBW family on
  the basis vector that it does not kill.
* `QuantumGroup.UhB.eq_zero_of_forall_stdRep_eq_zero`: an element that acts by zero in every
  `V_n` is zero.
* `QuantumGroup.UhB.eq_of_forall_stdRep_eq`: two elements that act in the same way in every
  `V_n` are equal.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Faithful

variable {k : Type*} [Field k] [CharZero k] {I : Type*} [Subsingleton I]
  (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) (i : I) {n : ℕ}

/-- `E^m e_j = 0` for `j < m`. -/
theorem stdEnd_E_pow_stdVec_of_lt {m j : ℕ} (h : j < m) :
    stdEnd k C t n ht (E k C t i ^ m) (stdVec k n j) = 0 := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply]
    cases j with
    | zero => rw [stdEnd_E_stdVec_zero, map_zero]
    | succ j => rw [stdEnd_E_stdVec_succ, map_smul, ih (by omega), smul_zero]

/-- `E^m e_m = [n] [n - 1] ⋯ [n - m + 1] e_0`. -/
theorem stdEnd_E_pow_stdVec_self (m : ℕ) :
    stdEnd k C t n ht (E k C t i ^ m) (stdVec k n m) =
      (∏ l ∈ Finset.range m, qInt (q k t ^ C.d i) ((n : ℤ) - l)) • stdVec k n 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, stdEnd_E_stdVec_succ, map_smul, ih, smul_smul,
      Finset.prod_range_succ, mul_comm]

omit [CharZero k] [Subsingleton I] in
/-- A diagonal matrix multiplies `e_j` by its `j`-th entry. -/
theorem diagonal_mulVec_stdVec (d : Fin (n + 1) → k⟦X⟧) (j : ℕ) (hj : j < n + 1) :
    (Matrix.diagonal d).mulVec (stdVec k n j) = d ⟨j, hj⟩ • stdVec k n j := by
  funext a
  rw [mulVec_stdVec, dif_pos hj, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply, stdVec]
  by_cases h : a = ⟨j, hj⟩
  · subst h
    simp
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h')), mul_zero]

end Faithful

section PBW

variable {k : Type*} [Field k] [CharZero k] {I : Type*} [DecidableEq I] [Subsingleton I]
  (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) (i : I) {n : ℕ}

omit [DecidableEq I] in
/-- The weights of `V_n`: `H e_a = (n - 2 a) e_a`. -/
theorem stdRep_H_eq_diagonal_intCast (j : I) :
    stdRep k C t n ht (H k C t j) = Matrix.diagonal fun a : Fin (n + 1) =>
      ((((n : ℤ) - 2 * (a : ℕ) : ℤ)) : k⟦X⟧) := by
  rw [stdRep_H, stdH]
  refine congrArg _ (funext fun a => ?_)
  rw [map_intCast]

/-- A member `F^(a) K_a H^κ E^(c)` of the PBW family of a one-letter word kills `e_j` for
`j < c`. -/
theorem stdEnd_pbwFamily_stdVec_of_lt
    (σ : (Fin [i].length → ℕ) × (Fin [i].length → ℕ) × (I →₀ ℕ)) {j : ℕ}
    (h : j < σ.2.1 (0 : Fin 1)) :
    stdEnd k C t n ht (pbwFamily k C t [i] σ) (stdVec k n j) = 0 := by
  rw [pbwFamily, map_mul, Module.End.mul_apply, pbwDividedE_singleton, dividedPowerB, map_smul,
    LinearMap.smul_apply, stdEnd_E_pow_stdVec_of_lt C ht i h, smul_zero, map_zero]

/-- The scalar by which the factors `K_a` and `E^(c)` of a member of the PBW family of a
one-letter word enter its action on `e_c`. -/
noncomputable def pbwScalar (t : k⟦X⟧) (n : ℕ)
    (σ : (Fin [i].length → ℕ) × (Fin [i].length → ℕ) × (I →₀ ℕ)) : k⟦X⟧ :=
  ((q k t ^ C.weight (fun _ => (n : ℤ)) (∑ r, σ.1 r • C.wordRoot [i] r) : (k⟦X⟧)ˣ) : k⟦X⟧) *
    (Ring.inverse (qFactorial (q k t ^ C.d i) (σ.2.1 (0 : Fin 1))) *
      ∏ l ∈ Finset.range (σ.2.1 (0 : Fin 1)), qInt (q k t ^ C.d i) ((n : ℤ) - l))

/-- A member `F^(a) K_a H^κ E^(c)` of the PBW family of a one-letter word sends `e_c` to a
multiple of `e_a`. -/
theorem stdEnd_pbwFamily_stdVec_self
    (σ : (Fin [i].length → ℕ) × (Fin [i].length → ℕ) × (I →₀ ℕ)) :
    stdEnd k C t n ht (pbwFamily k C t [i] σ) (stdVec k n (σ.2.1 (0 : Fin 1))) =
      (pbwScalar C i t n σ * ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k⟦X⟧) ^ σ.2.2 i) •
        stdVec k n (σ.1 (0 : Fin 1)) := by
  have hH := stdRep_H_eq_diagonal_intCast C ht (n := n)
  have hK := map_rootK_of_map_H_diagonal k C t (stdRep k C t n ht)
    (fun a _ => (n : ℤ) - 2 * (a : ℕ)) hH (∑ r, σ.1 r • C.wordRoot [i] r)
  have hM := map_cartanMonomial_of_map_H_diagonal k C t (stdRep k C t n ht)
    (fun a _ => (n : ℤ) - 2 * (a : ℕ)) hH σ.2.2
  have hprod : (σ.2.2.prod fun j e =>
        ((((C.d j : ℤ) * ((n : ℤ) - 2 * ((0 : ℕ) : ℤ)) : ℤ)) : k⟦X⟧) ^ e) =
      ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k⟦X⟧) ^ σ.2.2 i := by
    rw [Finsupp.prod_of_support_subset σ.2.2 (s := {i})
      (fun j _ => by rw [Finset.mem_singleton]; exact Subsingleton.elim j i) _
      (fun j _ => pow_zero _), Finset.prod_singleton]
    simp
  rw [pbwFamily, map_mul, Module.End.mul_apply, pbwDividedE_singleton, dividedPowerB, map_smul,
    LinearMap.smul_apply, stdEnd_E_pow_stdVec_self, map_smul, map_smul, map_mul,
    Module.End.mul_apply, stdEnd_apply _ _ (cartanMonomial k C t σ.2.2), hM,
    diagonal_mulVec_stdVec _ 0 (Nat.succ_pos n), map_smul, map_mul, Module.End.mul_apply,
    stdEnd_apply _ _ (rootK k C t _ : UhB k C t), hK,
    diagonal_mulVec_stdVec _ 0 (Nat.succ_pos n), map_smul, pbwDividedF_singleton,
    stdEnd_dividedPower_F_stdVec_zero, smul_smul, smul_smul, smul_smul, pbwScalar]
  congr 1
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hprod ⊢
  rw [hprod]
  ring

omit [DecidableEq I] [Subsingleton I] [CharZero k] in
/-- The quantum integers at the powers of `q = e^{t h}` have the integers as constant
coefficients. -/
theorem constantCoeff_qInt_q_pow [Algebra ℚ k] (d : ℕ) (m : ℤ) :
    constantCoeff (qInt (q k t ^ d) m) = (m : k) := by
  have h1 : Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) (q k t ^ d) = 1 := by
    ext
    rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]
    have h2 := q_coeff_zero k t
    rw [coeff_zero_eq_constantCoeff_apply] at h2
    simp [h2]
  have h3 := map_qInt (q k t ^ d) (constantCoeff : k⟦X⟧ →+* k) m
  rw [h1, qInt_one_unit] at h3
  exact h3

omit [DecidableEq I] [Subsingleton I] in
/-- The scalar `pbwScalar` is not divisible by `h` when `c ≤ n`. -/
theorem constantCoeff_pbwScalar_ne_zero
    (σ : (Fin [i].length → ℕ) × (Fin [i].length → ℕ) × (I →₀ ℕ))
    (h : σ.2.1 (0 : Fin 1) ≤ n) : constantCoeff (pbwScalar C i t n σ) ≠ 0 := by
  rw [pbwScalar, map_mul, map_mul, map_prod]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun l hl => ?_))
  · exact ((Units.isUnit _).map constantCoeff).ne_zero
  · exact (((isUnit_qFactorial_q_pow k t (C.d i) _).ringInverse).map constantCoeff).ne_zero
  · rw [constantCoeff_qInt_q_pow]
    have hl' := Finset.mem_range.1 hl
    have h2 : ((n : ℤ) - l) ≠ 0 := by omega
    exact_mod_cast h2

include i

/-- An element of `U_h` of rank one that acts by zero in every representation `V_n` is a
multiple of `h`. -/
theorem exists_eq_X_smul_of_forall_stdRep_eq_zero {z : UhB k C t}
    (hz : ∀ n, stdRep k C t n ht z = 0) : ∃ y : UhB k C t, z = (X : k⟦X⟧) • y := by
  classical
  obtain ⟨c, y, hzy⟩ :=
    exists_eq_sum_pbwFamily_add_X_smul k C t [i] (C.isLongestWord_singleton i) z
  suffices hc : c = 0 from ⟨y, by rw [hzy, hc, Finsupp.sum_zero_index, zero_add]⟩
  by_contra hc
  obtain ⟨σ₀, hσ₀, hmin⟩ := Finset.exists_min_image c.support (fun σ => σ.2.1 (0 : Fin 1))
    (Finsupp.support_nonempty_iff.2 hc)
  have hr : ∀ r : Fin [i].length, r = (0 : Fin 1) := fun r => Subsingleton.elim (α := Fin 1) r 0
  let S' := c.support.filter fun σ => σ.1 = σ₀.1 ∧ σ.2.1 = σ₀.2.1
  let P : Polynomial k := ∑ σ ∈ S', Polynomial.monomial (σ.2.2 i) (c σ)
  have hroot : ∀ n : ℕ, σ₀.1 (0 : Fin 1) ≤ n → σ₀.2.1 (0 : Fin 1) ≤ n →
      P.eval ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k) = 0 := by
    intro n han hcn
    have h0 : stdEnd k C t n ht z (stdVec k n (σ₀.2.1 (0 : Fin 1))) = 0 := by
      rw [stdEnd_apply, hz n, Matrix.zero_mulVec]
    have h1 : constantCoeff (stdEnd k C t n ht z (stdVec k n (σ₀.2.1 (0 : Fin 1)))
        ⟨σ₀.1 (0 : Fin 1), Nat.lt_succ_of_le han⟩) = 0 := by
      rw [h0, Pi.zero_apply, map_zero]
    rw [hzy, map_add, LinearMap.add_apply, Pi.add_apply, map_add, map_smul,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul,
      add_zero, Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_apply, map_sum] at h1
    have hterm : ∀ σ ∈ c.support,
        constantCoeff (stdEnd k C t n ht (PowerSeries.C (c σ) • pbwFamily k C t [i] σ)
          (stdVec k n (σ₀.2.1 (0 : Fin 1))) ⟨σ₀.1 (0 : Fin 1), Nat.lt_succ_of_le han⟩) =
        if σ.1 = σ₀.1 ∧ σ.2.1 = σ₀.2.1 then
          constantCoeff (pbwScalar C i t n σ₀) *
            (c σ * ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k) ^ σ.2.2 i)
        else 0 := by
      intro σ hσ
      rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, constantCoeff_C]
      rcases lt_or_eq_of_le (hmin σ hσ) with hlt | heq
      · rw [stdEnd_pbwFamily_stdVec_of_lt C ht i σ hlt, if_neg, Pi.zero_apply, map_zero,
          mul_zero]
        rintro ⟨-, h2⟩
        rw [h2] at hlt
        exact lt_irrefl _ hlt
      · have h2 : σ.2.1 = σ₀.2.1 := funext fun r => by rw [hr r]; exact heq.symm
        rw [heq, stdEnd_pbwFamily_stdVec_self, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : σ.1 = σ₀.1
        · have h3 : pbwScalar C i t n σ = pbwScalar C i t n σ₀ := by
            unfold pbwScalar
            rw [h1, h2]
          have h4 : stdVec k n (σ.1 (0 : Fin 1))
              ⟨σ₀.1 (0 : Fin 1), Nat.lt_succ_of_le han⟩ = 1 := by
            rw [stdVec, if_pos]
            rw [h1]
          rw [h4, mul_one, if_pos ⟨h1, h2⟩, map_mul, map_pow, map_intCast, h3]
          ring
        · have h4 : stdVec k n (σ.1 (0 : Fin 1))
              ⟨σ₀.1 (0 : Fin 1), Nat.lt_succ_of_le han⟩ = 0 := by
            rw [stdVec, if_neg]
            intro h3
            exact h1 (funext fun r => by rw [hr r]; exact h3.symm)
          rw [h4, mul_zero, map_zero, mul_zero, if_neg fun h => h1 h.1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left (constantCoeff_pbwScalar_ne_zero C i σ₀ hcn)
    have h4 : P.eval ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k) =
        ∑ σ ∈ S', c σ * ((((C.d i : ℤ) * (n : ℤ) : ℤ)) : k) ^ σ.2.2 i := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [h4]
    convert h3
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => ((((C.d i : ℤ) *
        ((m + (σ₀.1 (0 : Fin 1) + σ₀.2.1 (0 : Fin 1)) : ℕ) : ℤ) : ℤ)) : k)) ?_ ?_
    · intro a b hab
      have h1 := Int.cast_injective hab
      have h2 : ((C.d i : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
      have h3 := mul_left_cancel₀ h2 h1
      omega
    · intro m
      exact hroot _ (by omega) (by omega)
  have hcoeff : P.coeff (σ₀.2.2 i) = c σ₀ := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single σ₀]
    · rw [if_pos rfl]
    · intro σ hσ hne
      rw [if_neg]
      intro h
      refine hne (Prod.ext (Finset.mem_filter.1 hσ).2.1
        (Prod.ext (Finset.mem_filter.1 hσ).2.2 (Finsupp.ext fun j => ?_)))
      rw [Subsingleton.elim j i]
      exact h
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hσ₀, rfl, rfl⟩) h
  rw [hP, Polynomial.coeff_zero] at hcoeff
  exact Finsupp.mem_support_iff.1 hσ₀ hcoeff.symm

/-- **The representations `V_n` separate the elements of `U_h` of rank one**: an element that
acts by zero in every `V_n` is zero. -/
theorem eq_zero_of_forall_stdRep_eq_zero {z : UhB k C t}
    (hz : ∀ n, stdRep k C t n ht z = 0) : z = 0 := by
  have key : ∀ N : ℕ, ∃ y : UhB k C t,
      z = (X : k⟦X⟧) ^ N • y ∧ ∀ n, stdRep k C t n ht y = 0 := by
    intro N
    induction N with
    | zero => exact ⟨z, by rw [pow_zero, one_smul], hz⟩
    | succ N ih =>
      obtain ⟨y, hy, hy0⟩ := ih
      obtain ⟨y', hy'⟩ := exists_eq_X_smul_of_forall_stdRep_eq_zero C ht i hy0
      refine ⟨y', by rw [hy, hy', smul_smul, pow_succ], fun n => ?_⟩
      have h1 := hy0 n
      rw [hy', map_smul] at h1
      refine Matrix.ext fun a b => ?_
      have h2 := congrFun (congrFun h1 a) b
      rw [Matrix.smul_apply, smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left X_ne_zero
  exact (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance z fun N =>
    (key N).imp fun y hy => hy.1

/-- Two elements of `U_h` of rank one that act in the same way in every representation `V_n`
are equal. -/
theorem eq_of_forall_stdRep_eq {x y : UhB k C t}
    (h : ∀ n, stdRep k C t n ht x = stdRep k C t n ht y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_forall_stdRep_eq_zero C ht i fun n => by
    rw [map_sub, h n, sub_self])

end PBW

end UhB

end QuantumGroup

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations determined on a transcendence basis

In characteristic zero a derivation with values in a field that kills a subalgebra kills every
element algebraic over it. Hence a derivation is determined by its values on a set over which the
algebra is algebraic.
-/

open Polynomial

variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra A K]
  [Algebra k K]

/-- A derivation of a polynomial value with coefficients killed by the derivation. -/
theorem Derivation.map_eval_of_map_coeff_eq_zero (d : Derivation k A K) (a : A) (q : A[X])
    (hq : ∀ i, d (q.coeff i) = 0) :
    d (q.eval a) = algebraMap A K (q.derivative.eval a) * d a := by
  rw [Polynomial.eval_eq_sum_range, derivative_apply, map_sum, Polynomial.sum_over_range _
    fun m => by rw [zero_mul, C_0, zero_mul], eval_finsetSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, hq i, smul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul,
    Algebra.smul_def, Algebra.smul_def]
  simp only [eval_mul, eval_pow, eval_C, eval_X, map_mul, map_pow]
  rw [← _root_.map_natCast (algebraMap A K) i]
  ring

/-- In characteristic zero a derivation into a field that kills a set kills every element
algebraic over the subalgebra that this set generates. -/
theorem Derivation.eq_zero_of_isAlgebraic_adjoin [CharZero K] (d : Derivation k A K) (s : Set A)
    (hs : ∀ x ∈ s, d x = 0) (hinj : Function.Injective (algebraMap A K))
    [Algebra.IsAlgebraic (Algebra.adjoin k s) A] : d = 0 := by
  classical
  have hker : ∀ x ∈ Algebra.adjoin k s, d x = 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap c => exact d.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  ext a
  rw [Derivation.zero_apply]
  by_contra hne
  let P : ℕ → Prop := fun m => ∃ q : A[X],
    q ≠ 0 ∧ (∀ i, d (q.coeff i) = 0) ∧ q.eval a = 0 ∧ q.natDegree = m
  have hex : ∃ m, P m := by
    obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k s) a
    refine ⟨_, q.map (algebraMap (Algebra.adjoin k s) A), ?_, fun i => ?_, ?_, rfl⟩
    · rwa [Ne, Polynomial.map_eq_zero_iff Subtype.val_injective]
    · rw [coeff_map]; exact hker _ (q.coeff i).2
    · rwa [eval_map, ← aeval_def]
  obtain ⟨q, hq0, hqd, hqa, hqdeg⟩ := Nat.find_spec hex
  have : CharZero A :=
    ⟨fun i j h => Nat.cast_injective (R := K) (by rw [← _root_.map_natCast (algebraMap A K), h,
      _root_.map_natCast])⟩
  have h := d.map_eval_of_map_coeff_eq_zero a q hqd
  rw [hqa, map_zero] at h
  have hz : q.derivative.eval a = 0 :=
    (map_eq_zero_iff _ hinj).1 ((mul_eq_zero.1 h.symm).resolve_right hne)
  have : IsDomain A := hinj.isDomain
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0] at hqa hq0
    rw [eval_C] at hqa
    rw [hqa, C_0] at hq0
    exact hq0 rfl
  · have hd0 : q.derivative ≠ 0 := fun h0 => by
      rw [eq_C_of_derivative_eq_zero h0, natDegree_C] at hpos
      exact Nat.lt_irrefl 0 hpos
    refine Nat.find_min hex (m := q.derivative.natDegree) ?_
      ⟨q.derivative, hd0, fun i => ?_, hz, rfl⟩
    · exact lt_of_lt_of_eq (natDegree_derivative_lt hpos.ne') hqdeg
    · rw [coeff_derivative, Derivation.leibniz, hqd, smul_zero, add_zero, ← Nat.cast_succ,
        d.map_natCast, smul_zero]

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

/-!
# Extreme terms of Laurent polynomials

`HasTopTerm f d a` says that no exponent above `d` occurs in `f` and that `a` is the coefficient at
`d`. It is stable under sums and products, so it computes degrees of expanded expressions in which
one summand dominates.
-/

open LaurentPolynomial Finset

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- `f` has no coefficient above exponent `d`, and the coefficient `a` at `d`. -/
def HasTopTerm (f : R[T;T⁻¹]) (d : ℤ) (a : R) : Prop :=
  (∀ e, d < e → f.coeff e = 0) ∧ f.coeff d = a

theorem HasTopTerm.of_lt {f : R[T;T⁻¹]} {d e : ℤ} {a : R} (h : HasTopTerm f d a) (hde : d < e) :
    HasTopTerm f e 0 :=
  ⟨fun k hk => h.1 k (hde.trans hk), h.1 e hde⟩

theorem hasTopTerm_zero (d : ℤ) : HasTopTerm (0 : R[T;T⁻¹]) d 0 := by
  simp [HasTopTerm]

theorem hasTopTerm_C_mul_T (a : R) (d : ℤ) : HasTopTerm (C a * T d) d a := by
  constructor
  · intro e he
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne he.ne'
  · rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_same

theorem HasTopTerm.add {f g : R[T;T⁻¹]} {d : ℤ} {a b : R}
    (hf : HasTopTerm f d a) (hg : HasTopTerm g d b) : HasTopTerm (f + g) d (a + b) := by
  refine ⟨fun e he => ?_, ?_⟩ <;> simp [hf.2, hg.2]
  rw [hf.1 e he, hg.1 e he, add_zero]

theorem HasTopTerm.neg {f : R[T;T⁻¹]} {d : ℤ} {a : R} (hf : HasTopTerm f d a) :
    HasTopTerm (-f) d (-a) := by
  refine ⟨fun e he => ?_, ?_⟩ <;> simp [hf.2]
  exact hf.1 e he

theorem hasTopTerm_sum {ι : Type*} (s : Finset ι) {f : ι → R[T;T⁻¹]} {d : ℤ} {a : ι → R}
    (hf : ∀ i ∈ s, HasTopTerm (f i) d (a i)) : HasTopTerm (∑ i ∈ s, f i) d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTopTerm_zero d
  | insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem HasTopTerm.mul {f g : R[T;T⁻¹]} {d e : ℤ} {a b : R}
    (hf : HasTopTerm f d a) (hg : HasTopTerm g e b) : HasTopTerm (f * g) (d + e) (a * b) := by
  classical
  have hsupp : ∀ {h : R[T;T⁻¹]} {k : ℤ} {c : R}, HasTopTerm h k c →
      ∀ i ∈ h.coeff.support, i ≤ k := fun hh i hi => by
    by_contra hne
    exact Finsupp.mem_support_iff.1 hi (hh.1 i (not_le.1 hne))
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have := hsupp hf i hi; have := hsupp hg j hj
    have : i + j ≠ k := by omega
    simp [this]
  · rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [sum_eq_single d, sum_eq_single e]
    · simp [hf.2, hg.2]
    · intro j hj hje; simp [hje]
    · intro h; simp [Finsupp.notMem_support_iff.1 h]
    · intro i hi hid
      refine sum_eq_zero fun j hj => ?_
      have := hsupp hf i hi; have := hsupp hg j hj
      have : i + j ≠ d + e := by omega
      simp [this]
    · intro h; simp [Finsupp.notMem_support_iff.1 h]

theorem HasTopTerm.pow {f : R[T;T⁻¹]} {d : ℤ} {a : R} (hf : HasTopTerm f d a) (n : ℕ) :
    HasTopTerm (f ^ n) (n * d) (a ^ n) := by
  induction n with
  | zero => simpa using hasTopTerm_C_mul_T (1 : R) 0
  | succ n ih =>
    have h := ih.mul hf
    rw [pow_succ, pow_succ, Nat.cast_succ, add_one_mul]
    exact h

theorem HasTopTerm.ne_zero {f : R[T;T⁻¹]} {d : ℤ} {a : R} (hf : HasTopTerm f d a) (ha : a ≠ 0) :
    f ≠ 0 := fun h => ha (by simpa [h] using hf.2.symm)

theorem HasTopTerm.degree_eq {f : R[T;T⁻¹]} {d : ℤ} {a : R} (hf : HasTopTerm f d a) (ha : a ≠ 0) :
    f.degree = d := by
  refine le_antisymm (Finset.max_le fun i hi => ?_) (Finset.le_max ?_)
  · refine WithBot.coe_le_coe.2 ?_
    by_contra hne
    exact Finsupp.mem_support_iff.1 hi (hf.1 i (not_le.1 hne))
  · rwa [Finsupp.mem_support_iff, hf.2]

end LaurentPolynomial

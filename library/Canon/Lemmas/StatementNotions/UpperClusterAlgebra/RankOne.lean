/-
The cluster algebras of rank one.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Rank one

A cluster algebra of rank one has two clusters `x` and `x'`, whose product `x x'` is a coefficient.
An element that is a Laurent polynomial in both is a polynomial in `x` and `x'`.

## Main results

* `StatementNotions.mem_adjoin_pair_of_laurent`: the statement for two elements of a field.
* `StatementNotions.mem_adjoin_pair_of_mem_laurentRing`: the statement for a seed of rank one.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra Polynomial

section Field

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {x x' : F} {a : R}

/-- If `x x'` is in the ground ring, then a polynomial in `x`, times a power of `x'` not less than
the degree, is a polynomial in `x'`. -/
theorem exists_aeval_mul_pow_eq (h : x * x' = algebraMap R F a) {K : ℕ} {u : R[X]}
    (hu : u.natDegree ≤ K) : ∃ s : R[X], aeval x u * x' ^ K = aeval x' s := by
  refine ⟨∑ i ∈ Finset.range (K + 1), C (u.coeff i * a ^ i) * X ^ (K - i), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hu), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow, ← h, Algebra.smul_def, mul_pow,
    ← Nat.add_sub_cancel' hi', pow_add, Nat.add_sub_cancel_left]
  ring

/-- If the product of `x` and `x'` is a nonzero element of the ground ring, then an element that is
a Laurent polynomial in `x` and in `x'` is a polynomial in `x` and `x'`. -/
theorem mem_adjoin_pair_of_laurent [IsDomain R] (ha : a ≠ 0) (hx' : Transcendental R x')
    (h : x * x' = algebraMap R F a) {z : F} {N M : ℕ} {p q : R[X]}
    (hp : z * x ^ N = aeval x p) (hq : z * x' ^ M = aeval x' q) :
    z ∈ Algebra.adjoin R {x, x'} := by
  have hpoly : ∀ u : R[X], aeval x u ∈ Algebra.adjoin R {x, x'} ∧
      aeval x' u ∈ Algebra.adjoin R {x, x'} := fun u =>
    ⟨Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton R x),
      Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton R x')⟩
  have hx0 : x' ≠ 0 := fun h0 => hx' (h0 ▸ isAlgebraic_zero)
  set u := p /ₘ X ^ N
  set r := p %ₘ X ^ N
  have hur : r + X ^ N * u = p := modByMonic_add_div p (X ^ N)
  set w := z - aeval x u with hw
  have hr : w * x ^ N = aeval x r := by
    rw [hw, sub_mul, hp, ← hur]
    simp
    ring
  have hrN : r.natDegree ≤ N := by
    refine natDegree_le_of_degree_le ((degree_modByMonic_lt p (monic_X_pow N)).le.trans ?_)
    simp
  obtain ⟨s, hs⟩ := exists_aeval_mul_pow_eq h hrN
  obtain ⟨t, ht⟩ := exists_aeval_mul_pow_eq h le_rfl (u := u)
  have hwL : w * x' ^ (M + u.natDegree) = aeval x' (q * X ^ u.natDegree - t * X ^ M) := by
    rw [hw, map_sub, map_mul, map_mul, ← ht, ← hq]
    simp
    ring
  set q₁ := q * X ^ u.natDegree - t * X ^ M
  have hq₁ : C (a ^ N) * q₁ = s * X ^ (M + u.natDegree) := by
    refine (transcendental_iff_injective.1 hx') ?_
    rw [map_mul, map_mul, ← hwL, ← hs, ← hr, aeval_C, map_pow, ← h]
    simp
    ring
  have hdvd : X ^ (M + u.natDegree) ∣ q₁ := X_pow_dvd_iff.2 fun d hd => by
    have h0 := congrArg (fun g => coeff g d) hq₁
    simp only [coeff_C_mul, coeff_mul_X_pow', if_neg (not_le.2 hd)] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ ha)
  obtain ⟨q', hq'⟩ := hdvd
  have hwq : w = aeval x' q' := by
    refine mul_right_cancel₀ (pow_ne_zero (M + u.natDegree) hx0) ?_
    rw [hwL, hq', map_mul, map_pow, aeval_X, mul_comm]
  rw [← sub_add_cancel z (aeval x u), ← hw, hwq]
  exact add_mem (hpoly q').2 (hpoly u).1

end Field

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F]

/-- In rank one a Laurent polynomial in the cluster is a polynomial over a power of the variable. -/
theorem exists_of_mem_laurentRing {S : SemifieldSeed P F (Fin 1)} {z : F} (h : z ∈ S.laurentRing) :
    ∃ (N : ℕ) (p : (MonoidAlgebra ℤ P)[X]), z * S.x 0 ^ N = aeval (S.x 0) p := by
  have hx : S.x 0 ≠ 0 := S.algebraicIndependent.ne_zero 0
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> obtain rfl := Subsingleton.elim i 0
    · exact ⟨0, X, by simp⟩
    · exact ⟨1, 1, by simp [hx]⟩
  | algebraMap a => exact ⟨0, C a, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨N, p, hp⟩ := hz
    obtain ⟨M, q, hq⟩ := hw
    refine ⟨N + M, p * X ^ M + q * X ^ N, ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq]
    simp
    ring
  | mul z w _ _ hz hw =>
    obtain ⟨N, p, hp⟩ := hz
    obtain ⟨M, q, hq⟩ := hw
    refine ⟨N + M, p * q, ?_⟩
    rw [map_mul, ← hp, ← hq]
    ring

/-- **In rank one a Laurent polynomial in both clusters is a polynomial in the two variables.** -/
theorem mem_adjoin_pair_of_mem_laurentRing {S : SemifieldSeed P F (Fin 1)} {z : F}
    (h : z ∈ S.laurentRing) (h' : z ∈ (S.mutate 0).laurentRing) :
    z ∈ Algebra.adjoin (MonoidAlgebra ℤ P) {S.x 0, (S.mutate 0).x 0} := by
  have := CoefficientSemifield.isDomain_groupRing P
  obtain ⟨N, p, hp⟩ := exists_of_mem_laurentRing h
  obtain ⟨M, q, hq⟩ := exists_of_mem_laurentRing h'
  have hx : S.x 0 ≠ 0 := S.algebraicIndependent.ne_zero 0
  have hu : (SemifieldSeed.coeff (S.y 0 + 1) : F) ≠ 0 :=
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have hxx : S.x 0 * (S.mutate 0).x 0 = algebraMap _ F
      ((MonoidAlgebra.of ℤ P (S.y 0) + 1) * MonoidAlgebra.of ℤ P (S.y 0 + 1)⁻¹) := by
    have hinv : algebraMap _ F (MonoidAlgebra.of ℤ P (S.y 0 + 1)⁻¹) =
        (SemifieldSeed.coeff (S.y 0 + 1) : F)⁻¹ := map_inv SemifieldSeed.coeff _
    rw [map_mul, hinv, map_add, map_one]
    simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable,
      Fin.prod_univ_one, S.B_self, neg_zero, Int.toNat_zero, pow_zero, mul_one]
    change _ = (SemifieldSeed.coeff (S.y 0) + 1) * _
    field_simp
  refine mem_adjoin_pair_of_laurent (fun h0 => ?_)
    ((S.mutate 0).algebraicIndependent.transcendental 0) hxx hp hq
  have h2 := congrArg (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)) h0
  simp at h2

end StatementNotions

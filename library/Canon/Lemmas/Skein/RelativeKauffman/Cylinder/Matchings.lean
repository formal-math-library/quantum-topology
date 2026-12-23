/-
Counting the perfect matchings of an even number of points.
-/
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Perfect matchings of `2n` points

A perfect matching of the points `0, …, 2n - 1` is a fixed-point-free involution of `Fin (2 * n)`:
the permutation exchanging the two points of each pair.  The basis of the relative Kauffman skein
module of the cylinder with `2n` framed points is indexed by these matchings, and its rank
`(2n - 1)!!` is their number.

## Main results

* `Skein.RelKauffmanCylinder.cycleType_eq_replicate_iff`: the fixed-point-free involutions of
  `2n` points are the permutations with `n` cycles of length two.
* `Skein.RelKauffmanCylinder.card_matchings`: there are `(2n - 1)!!` of them.
* `Skein.RelKauffmanCylinder.card_le_of_matchings`: a labelling of the points which two
  fixed-point-free permutations respect takes at most `n` values, and if it takes `n` values
  the two permutations are equal.
-/

open Equiv

namespace Skein

namespace RelKauffmanCylinder

/-- A permutation of `2n` points is a fixed-point-free involution exactly when it is a product of
`n` disjoint transpositions, that is, when its cycle type is `n` times the number `2`. -/
theorem cycleType_eq_replicate_iff {n : ℕ} (g : Perm (Fin (2 * n))) :
    g.cycleType = Multiset.replicate n 2 ↔ g * g = 1 ∧ ∀ i, g i ≠ i := by
  constructor
  · intro h
    have hord : orderOf g ∣ 2 := by
      rw [← Perm.lcm_cycleType, h]
      exact Multiset.lcm_dvd.mpr fun b hb => by rw [Multiset.eq_of_mem_replicate hb]
    refine ⟨by rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp hord, fun i => ?_⟩
    have hs : g.support = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← Perm.sum_cycleType, h, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    exact Perm.mem_support.mp (hs ▸ Finset.mem_univ i)
  · rintro ⟨h2, hfix⟩
    have hord : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2)
    have hall : ∀ b ∈ g.cycleType, b = 2 := fun b hb =>
      le_antisymm (Nat.le_of_dvd two_pos ((Perm.dvd_of_mem_cycleType hb).trans hord))
        (Perm.two_le_of_mem_cycleType hb)
    have hrep := Multiset.eq_replicate_card.mpr hall
    have hs : g.support = Finset.univ := by
      ext i
      simp [Perm.mem_support, hfix i]
    have hsum := Perm.sum_cycleType g
    rw [hs, Finset.card_univ, Fintype.card_fin, hrep, Multiset.sum_replicate, smul_eq_mul,
      mul_comm] at hsum
    rw [hrep, Nat.eq_of_mul_eq_mul_left two_pos hsum]

/-- **The number of perfect matchings.**  There are `(2n - 1)!! = (2n - 1)(2n - 3) ⋯ 3 · 1`
fixed-point-free involutions of `2n` points; for `n = 0` this number is `1`. -/
theorem card_matchings (n : ℕ) :
    Fintype.card {g : Perm (Fin (2 * n)) // g * g = 1 ∧ ∀ i, g i ≠ i} =
      Nat.doubleFactorial (2 * n - 1) := by
  classical
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun g : Perm (Fin (2 * n)) => g * g = 1 ∧ ∀ i, g i ≠ i) =
      Finset.univ.filter fun g : Perm (Fin (2 * n)) => g.cycleType = Multiset.replicate n 2 := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cycleType_eq_replicate_iff g).symm
  rw [hset]
  have key := Perm.card_of_cycleType_mul_eq (α := Fin (2 * n)) (Multiset.replicate n 2)
  rw [if_pos ⟨by simp [mul_comm], fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩] at key
  have hprod : ∏ k ∈ (Multiset.replicate n 2).toFinset,
      ((Multiset.replicate n 2).count k).factorial = n.factorial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hfin : (Multiset.replicate n 2).toFinset = {2} := by
        ext k
        simp [hn.ne']
      rw [hfin, Finset.prod_singleton, Multiset.count_replicate_self]
  rw [hprod, Multiset.sum_replicate, Multiset.prod_replicate, Fintype.card_fin, smul_eq_mul,
    mul_comm n 2, Nat.sub_self, Nat.factorial_zero, one_mul] at key
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using key
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 : (2 * (k + 1)).factorial = 2 ^ (k + 1) * (k + 1).factorial *
        Nat.doubleFactorial (2 * (k + 1) - 1) := by
      have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul] at hfac
      rw [hfac]
      rfl
    rw [h2, mul_comm] at key
    exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- **A labelling respected by two matchings.**  Let `m` and `m'` be fixed-point-free
permutations of `2n` points and `f` a map from the points onto a finite set which takes the same
value on `i` and `m i`, and on `i` and `m' i`, for every point `i`.  Then `f` takes at most `n`
values, and if it takes exactly `n` values then `m = m'`: every value is then taken at exactly
two points, which both permutations must exchange. -/
theorem card_le_of_matchings {n : ℕ} {κ : Type*} [Fintype κ] (m m' : Perm (Fin (2 * n)))
    (hm : ∀ i, m i ≠ i) (hm' : ∀ i, m' i ≠ i) (f : Fin (2 * n) → κ)
    (hf : Function.Surjective f) (h : ∀ i, f (m i) = f i) (h' : ∀ i, f (m' i) = f i) :
    Fintype.card κ ≤ n ∧ (Fintype.card κ = n → m = m') := by
  classical
  have hfib : ∀ c, 2 ≤ (Finset.univ.filter fun i => f i = c).card := by
    intro c
    obtain ⟨i, rfl⟩ := hf c
    exact Finset.one_lt_card.mpr ⟨i, by simp, m i, by simp [h], (hm i).symm⟩
  have hsum : ∑ c, (Finset.univ.filter fun i => f i = c).card = 2 * n := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x)), Finset.card_univ,
      Fintype.card_fin]
  have hle : 2 * Fintype.card κ ≤ 2 * n := by
    rw [← hsum, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c _ => hfib c
  refine ⟨by omega, fun hκ => ?_⟩
  have hcard : ∀ c, (Finset.univ.filter fun i => f i = c).card = 2 := by
    intro c
    have hc := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : κ => 2)
      (g := fun c => (Finset.univ.filter fun i => f i = c).card) fun c _ => hfib c).mp
      (by rw [hsum, Finset.sum_const, Finset.card_univ, hκ, smul_eq_mul, mul_comm]) c
      (Finset.mem_univ c)
    exact hc.symm
  ext i
  obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp (hcard (f i))
  have hi : i ∈ ({x, y} : Finset (Fin (2 * n))) := hF ▸ (by simp)
  have hmi : m i ∈ ({x, y} : Finset (Fin (2 * n))) := hF ▸ (by simp [h])
  have hm'i : m' i ∈ ({x, y} : Finset (Fin (2 * n))) := hF ▸ (by simp [h'])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hmi hm'i
  have h1 := hm i
  have h2 := hm' i
  congr 1
  rcases hi with rfl | rfl <;> rcases hmi with h3 | h3 <;> rcases hm'i with h4 | h4 <;> simp_all

end RelKauffmanCylinder

end Skein

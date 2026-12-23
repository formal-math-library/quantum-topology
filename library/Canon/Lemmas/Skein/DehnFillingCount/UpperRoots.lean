/-
The roots of `-1` of odd order in the upper half plane.
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Set.Card

/-!
# Roots of `-1` of odd order

Complex conjugation pairs the `2 m` non-real roots of order `2 m + 1` of `-1`, and the only real
one is `-1`.

## Main results

* `Complex.ncard_pow_eq_neg_one_im_pos`: `m` of the roots lie in the upper half plane.
-/

open scoped ComplexConjugate

namespace Complex

/-- The only real root of odd order of `-1` is `-1`. -/
theorem eq_neg_one_of_pow_eq_neg_one_of_im_eq_zero {m : ℕ} {z : ℂ}
    (h : z ^ (2 * m + 1) = -1) (him : z.im = 0) : z = -1 := by
  have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
  have hr : z.re ^ (2 * m + 1) = (-1 : ℝ) ^ (2 * m + 1) := by
    rw [(odd_two_mul_add_one m).neg_one_pow]
    exact_mod_cast (by rw [← ofReal_inj, ofReal_pow, hz, h]; simp : z.re ^ (2 * m + 1) = (-1 : ℝ))
  rw [← hz, (odd_two_mul_add_one m).strictMono_pow.injective hr]
  simp

/-- Exactly `m` of the roots of order `2 m + 1` of `-1` lie in the upper half plane. -/
theorem ncard_pow_eq_neg_one_im_pos (m : ℕ) :
    {z : ℂ | z ^ (2 * m + 1) = -1 ∧ z ≠ -1 ∧ 0 < z.im}.ncard = m := by
  classical
  set k := 2 * m + 1 with hk
  have hk0 : 0 < k := Nat.succ_pos _
  have hprim := Complex.isPrimitiveRoot_exp k hk0.ne'
  set R := Polynomial.nthRootsFinset k (-1 : ℂ)
  have hR : R.card = k := by
    rw [show R = (Polynomial.nthRoots k (-1 : ℂ)).toFinset from Polynomial.nthRootsFinset_def ..,
      Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup (neg_ne_zero.2 one_ne_zero)),
      hprim.card_nthRoots, if_pos ⟨-1, (odd_two_mul_add_one m).neg_one_pow⟩]
  have hmem : ∀ z : ℂ, z ∈ R ↔ z ^ k = -1 := fun z => Polynomial.mem_nthRootsFinset hk0 _
  have hconj : ∀ z : ℂ, conj z ∈ R ↔ z ∈ R := fun z => by
    rw [hmem, hmem, ← map_pow, ← (starRingEnd ℂ).injective.eq_iff (a := z ^ k)]
    simp
  set U := R.filter fun z => 0 < z.im
  set D := R.filter fun z => z.im < 0
  have hUD : U.card = D.card :=
    Finset.card_bij (fun z _ => conj z)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_filter.2 ⟨(hconj z).2 h1, by simpa using h2⟩)
      (fun _ _ _ _ h => (starRingEnd ℂ).injective h)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
        exact ⟨conj z, Finset.mem_filter.2 ⟨(hconj z).2 h1, by simpa using h2⟩, conj_conj z⟩)
  have hsplit : R = insert (-1) (U ∪ D) := by
    ext z
    constructor
    · intro hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · simp [D, hz, h]
      · simp [eq_neg_one_of_pow_eq_neg_one_of_im_eq_zero ((hmem z).1 hz) h]
      · simp [U, hz, h]
    · intro hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (hmem _).2 (odd_two_mul_add_one m).neg_one_pow
      · rcases Finset.mem_union.1 hz with h | h <;> exact (Finset.mem_filter.1 h).1
  have hcard : k = 1 + (U.card + D.card) := by
    have h := congrArg Finset.card hsplit
    rw [Finset.card_insert_of_notMem (by simp [U, D]),
      Finset.card_union_of_disjoint
        (show Disjoint U D from Finset.disjoint_filter.2 fun z _ h h' => lt_asymm h h')] at h
    omega
  have hset : {z : ℂ | z ^ k = -1 ∧ z ≠ -1 ∧ 0 < z.im} = ↑U := by
    ext z
    simp only [U, Set.mem_ofPred_eq, Finset.coe_filter, hmem]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => by simp [e] at h, h.2⟩⟩
  rw [hset, Set.ncard_coe_finset]
  omega

end Complex

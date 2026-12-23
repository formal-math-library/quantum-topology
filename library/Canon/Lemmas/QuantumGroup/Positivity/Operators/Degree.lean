import Canon.Lemmas.QuantumGroup.Positivity.Operators.Crossing

/-!
# The degree of a product of crossings

Let `form` be a symmetric pairing of the colours with `form i i = 2` and `form i k = -a i k` for
`i < k`.  Twice the degree shift of the product of crossings along `u`, less the number of entries
of `p'` and plus that of `p`, is minus the sum of the pairings over the inversions of the
permutation `p' u p⁻¹` of the places.

* `QuantumGroup.PositivityRoute.Young.crossingShift_eq`: the identity.
-/

open Equiv MvPolynomial.Schubert

namespace QuantumGroup.PositivityRoute.Young

variable {n : ℕ} {J : Type*} [LinearOrder J] (c : Fin (n + 1) → J) (a : J → J → ℕ)

/-- The number of the entries of a layout moved by a colour preserving permutation, with
multiplicities. -/
theorem sum_entries_mul_inv {u : Perm (Fin (n + 1))} (hu : IsPreserving c u)
    (p : Perm (Fin (n + 1))) :
    ∑ z ∈ entries c ⇑(p * u⁻¹), a (c z.1) (c z.2) = ∑ z ∈ entries c p, a (c z.1) (c z.2) := by
  have h : ⇑(p * u⁻¹) = ⇑p ∘ ⇑u.symm := rfl
  rw [h, ← map_entries c u hu, Finset.sum_map]
  simp [hu _]

/-- The degree of a product of crossings in terms of the inversions of the places. -/
theorem crossingShift_eq (hc : Monotone c) (form : J → J → ℤ) (hdiag : ∀ i, form i i = 2)
    (hsymm : ∀ i k, form i k = form k i) (hform : ∀ i k, i < k → form i k = -(a i k : ℤ))
    {p p' u : Perm (Fin (n + 1))} (hp : IsLayout c p) (hp' : IsLayout c p')
    (hu : IsPreserving c u) :
    2 * crossingShift c a p p' u - (∑ z ∈ entries c p', a (c z.1) (c z.2) : ℕ) +
        (∑ z ∈ entries c p, a (c z.1) (c z.2) : ℕ) =
      -∑ x, ∑ y, if x < y ∧ (p' * u * p⁻¹) y < (p' * u * p⁻¹) x
        then form (c (p⁻¹ x)) (c (p⁻¹ y)) else 0 := by
  set q := p * u⁻¹ with hq
  let S : ℤ := ∑ x, ∑ y,
    if q x < q y ∧ p' y < p' x then form (c x) (c y) else 0
  have hS : (∑ x, ∑ y, if x < y ∧ (p' * u * p⁻¹) y < (p' * u * p⁻¹) x
      then form (c (p⁻¹ x)) (c (p⁻¹ y)) else 0) = S := by
    rw [← Equiv.sum_comp q]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp q]
    have hcol : ∀ x, c (u.symm x) = c x := fun x => by
      conv_rhs => rw [← u.apply_symm_apply x, hu]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [hq, Perm.mul_apply, hcol]
  rw [hS]
  have key : ∀ x y, (if q x < q y ∧ p' y < p' x then form (c x) (c y) else 0) =
      -(if (x, y) ∈ entries c p' \ entries c q then (a (c x) (c y) : ℤ) else 0) -
        (if (y, x) ∈ entries c q \ entries c p' then (a (c y) (c x) : ℤ) else 0) +
      2 * (if c x = c y ∧ q x < q y ∧ p' y < p' x then 1 else 0) := by
    intro x y
    simp only [Finset.mem_sdiff, mem_entries]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hpx : p' x ≠ p' y := fun h => hxy (p'.injective h)
    have hqx : q x ≠ q y := fun h => hxy (q.injective h)
    rcases lt_trichotomy (c x) (c y) with hc | hc | hc
    · simp only [hc, not_lt_of_ge hc.le, hc.ne, false_and, true_and, not_false_eq_true, and_true,
        ite_false, sub_zero, mul_zero, add_zero, hform _ _ hc, not_lt,
        hqx.le_iff_lt, and_comm]
      split_ifs <;> simp_all
    · simp only [hc, lt_irrefl, false_and, true_and, hdiag]
      split_ifs <;> simp_all
    · simp only [hc, not_lt_of_ge hc.le, hc.ne', false_and, true_and, ite_false, neg_zero,
        zero_sub, mul_zero, add_zero, hsymm (c x), hform _ _ hc, not_lt, hpx.symm.le_iff_lt]
      split_ifs <;> simp_all
  have h1 : ∀ Z : Finset (Fin (n + 1) × Fin (n + 1)),
      (∑ x, ∑ y, if (x, y) ∈ Z then (a (c x) (c y) : ℤ) else 0) =
        ∑ z ∈ Z, (a (c z.1) (c z.2) : ℤ) := by
    intro Z
    rw [← Fintype.sum_prod_type' (f := fun x y => if (x, y) ∈ Z then (a (c x) (c y) : ℤ) else 0),
      Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : (∑ x, ∑ y, if c x = c y ∧ q x < q y ∧ p' y < p' x then (1 : ℤ) else 0) =
      Perm.coxeterLength n u := by
    rw [hLenInv n, inversionCount, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp u]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp u]
    refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    simp only [hq, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply, hu x, hu y]
    constructor
    · rintro ⟨hc, h1, h2⟩
      refine ⟨?_, ?_⟩
      · rcases lt_trichotomy x y with h | h | h
        · exact h
        · exact absurd (congrArg p h) h1.ne
        · exact absurd (hp _ _ hc.symm h) (lt_asymm h1)
      · rcases lt_trichotomy (u y) (u x) with h | h | h
        · exact h
        · exact absurd (congrArg p' h) h2.ne
        · exact absurd (hp' _ _ (by rw [hu, hu, hc]) h) (lt_asymm h2)
    · rintro ⟨h1, h2⟩
      have hcp : c x = c y → (p x < p y ∧ p' (u y) < p' (u x)) := fun h =>
        ⟨hp _ _ h h1, hp' _ _ (by rw [hu, hu, h]) h2⟩
      have heq : c x = c y :=
        le_antisymm (hc h1.le) (by have h := hc h2.le; rwa [hu, hu] at h)
      exact ⟨heq, hcp heq⟩
  have hs1 := Finset.sum_sdiff_sub_sum_sdiff (s₁ := entries c p') (s₂ := entries c q)
    (f := fun z : Fin (n + 1) × Fin (n + 1) => (a (c z.1) (c z.2) : ℤ))
  have hs2 := sum_entries_mul_inv c a hu p
  rw [← hq] at hs2
  have hSval : S = -(∑ z ∈ entries c p' \ entries c q, (a (c z.1) (c z.2) : ℤ)) -
      (∑ z ∈ entries c q \ entries c p', (a (c z.1) (c z.2) : ℤ)) +
        2 * Perm.coxeterLength n u := by
    simp only [S, key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, h1, h2]
    rw [Finset.sum_comm]
    simp only [h1]
  rw [hSval, crossingShift, leadingSet, ← hq, ← hs2]
  push_cast
  linarith

end QuantumGroup.PositivityRoute.Young

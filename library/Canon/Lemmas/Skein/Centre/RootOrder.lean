/-
The order of the fourth power of an element whose order is not divisible by four.
-/
import Mathlib.GroupTheory.OrderOfElement

/-!
# The fourth power of an element whose order is not divisible by four

Let `a` be an element of finite order `n` of a monoid, with `4 ∤ n`, and let `N` be the order of
`a ^ 4`.  Then `N` is odd and `n` is `N` or `2 * N`; in particular `a ^ (2 * N) = 1`.  For a root
of unity `ζ` this is the arithmetic of the Chebyshev–Frobenius homomorphism of level `N`:
`ζ ^ (N ^ 2)` is `1` or `-1`, and threading the `N`-th Chebyshev polynomial gives central
elements.

## Main results

* `odd_orderOf_pow_four`: `N` is odd, and `n = N` or `n = 2 * N`.
* `pow_two_mul_orderOf_pow_four`: `a ^ (2 * N) = 1`.
-/

/-- Let `a` be an element of finite order of a monoid whose order is not divisible by `4`.  Then
the order of `a ^ 4` is odd, and the order of `a` is the order of `a ^ 4` or twice it. -/
theorem odd_orderOf_pow_four {G : Type*} [Monoid G] {a : G} (ha : IsOfFinOrder a)
    (h4 : ¬ 4 ∣ orderOf a) :
    Odd (orderOf (a ^ 4)) ∧
      (orderOf a = orderOf (a ^ 4) ∨ orderOf a = 2 * orderOf (a ^ 4)) := by
  rw [ha.orderOf_pow]
  have h0 : 0 < orderOf a := ha.orderOf_pos
  generalize orderOf a = n at h4 h0 ⊢
  have hg : Nat.gcd n 4 = Nat.gcd (n % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec]
  have hr : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h
  · rw [hg, h, Nat.gcd_one_left, Nat.div_one]
    exact ⟨Nat.odd_iff.2 (by omega), Or.inl rfl⟩
  · rw [hg, h, show Nat.gcd 2 4 = 2 from rfl]
    exact ⟨Nat.odd_iff.2 (by omega), Or.inr (by omega)⟩
  · rw [hg, h, show Nat.gcd 3 4 = 1 from rfl, Nat.div_one]
    exact ⟨Nat.odd_iff.2 (by omega), Or.inl rfl⟩

/-- Let `a` be an element of finite order of a monoid whose order is not divisible by `4`, and
`N` the order of `a ^ 4`.  Then `a ^ (2 * N) = 1`. -/
theorem pow_two_mul_orderOf_pow_four {G : Type*} [Monoid G] {a : G} (ha : IsOfFinOrder a)
    (h4 : ¬ 4 ∣ orderOf a) : a ^ (2 * orderOf (a ^ 4)) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  rcases (odd_orderOf_pow_four ha h4).2 with h | h
  · exact h ▸ Dvd.intro_left 2 rfl
  · exact h ▸ dvd_rfl

import Canon.NumberTheory.PrimitiveRoot.Elementary
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace PrimitiveRootElementarySanity

/-- Repeated squaring computes the power. -/
private theorem npowBinRec_eq_pow {M : Type*} [Monoid M] (m : ℕ) (a : M) :
    npowBinRec m a = a ^ m := by
  induction m with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ m ih => rw [npowBinRec_succ, ih, pow_succ]

/-- The multiplicative order of `3` modulo `10` is `4`
(`3, 9, 7, 1`). -/
theorem orderOf_three_mod_ten : orderOf ((3 : ℤ) : ZMod 10) = 4 := by
  push_cast
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- Degenerate case for `nt-def-multiplicative-order`: off the sources' hypothesis
`gcd(a, n) = 1`, no positive power of `2` is `≡ 1 (mod 4)` (`2, 0, 0, …`), and Mathlib's order is
`0`. -/
theorem orderOf_two_mod_four : orderOf ((2 : ℤ) : ZMod 4) = 0 := by
  push_cast
  rw [orderOf_eq_zero_iff']
  intro k hk h
  obtain _ | _ | k := k
  · omega
  · exact absurd h (by decide)
  · rw [show k + 1 + 1 = k + 2 by rfl, pow_add, show (2 : ZMod 4) ^ 2 = 0 by decide,
      mul_zero] at h
    exact absurd h (by decide)

/-- Degenerate case for `nt-def-multiplicative-order`: modulo `1` every integer has order `1`
(`ZMod 1` is the zero ring). -/
theorem orderOf_intCast_zmod_one (a : ℤ) : orderOf (a : ZMod 1) = 1 :=
  orderOf_eq_one_iff.2 (Subsingleton.elim _ _)

/-- `2` is a primitive root modulo `5`; its powers
`2, 4, 3, 1` have order `φ(5) = 4`. -/
theorem isPrimitiveRootMod_five_two : ZMod.IsPrimitiveRootMod 5 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf, Nat.totient_prime Nat.prime_five]
  push_cast
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- `2` is a primitive root modulo the composite `9`: its order is `φ(9) = 6`, not `9 − 1`. -/
theorem isPrimitiveRootMod_nine_two : ZMod.IsPrimitiveRootMod 9 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf, show (9 : ℕ) = 3 ^ 2 by norm_num,
    Nat.totient_prime_pow Nat.prime_three (by norm_num)]
  push_cast
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- If `a` is a primitive root modulo `n`, the powers
`[a]^i` for `0 ≤ i < φ(n)` are pairwise distinct and every unit of `ℤ_n` is one of them. -/
theorem IsPrimitiveRootMod.pow_bijective {n : ℕ} {a : ℤ} (h : ZMod.IsPrimitiveRootMod n a) :
    (∀ i j : ℕ, i < n.totient → j < n.totient → (a : ZMod n) ^ i = (a : ZMod n) ^ j → i = j) ∧
      ∀ u : (ZMod n)ˣ, ∃ i < n.totient, (a : ZMod n) ^ i = u := by
  obtain ⟨hn, hr⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun i j hi hj hij => hr.pow_inj hi hj hij, fun u => ?_⟩
  obtain ⟨ζ, hζ⟩ := hr.isUnit (Nat.totient_pos.2 hn).ne'
  rw [← hζ, IsPrimitiveRoot.coe_units_iff] at hr
  let g : Fin n.totient → (ZMod n)ˣ := fun i => ζ ^ (i : ℕ)
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨fun i j hij => ?_, ?_⟩
    · exact Fin.ext (hr.pow_inj i.2 j.2 hij)
    · rw [Fintype.card_fin, ZMod.card_units_eq_totient]
  obtain ⟨i, hi⟩ := hg.2 u
  exact ⟨i, i.2, by rw [← hζ, ← Units.val_pow_eq_pow_val]; exact congrArg Units.val hi⟩

/-- Degenerate case for `nt-def-primitive-root-modulo-n`: no integer is a primitive root modulo
`0` (the sources take `n > 0`; Mathlib's `φ 0 = 0`). -/
theorem not_isPrimitiveRootMod_zero (a : ℤ) : ¬ZMod.IsPrimitiveRootMod 0 a :=
  fun h => lt_irrefl 0 h.1

/-- If the test outputs ⸢composite⸣ on `n`, whatever
the bases, then `n` is not prime. -/
theorem not_prime_of_fermatTest_eq_false {n : ℕ} (αs : List {α : ZMod n // α ≠ 0})
    (h : Nat.fermatTest n αs = false) : ¬n.Prime := by
  intro hp
  have := Fact.mk hp
  rw [Nat.fermatTest, List.all_eq_false] at h
  obtain ⟨α, -, hα⟩ := h
  rw [npowBinRec_eq_pow, decide_eq_true_iff] at hα
  exact hα (ZMod.pow_card_sub_one_eq_one α.2)

/-- `nt-con-fermat-primality-test` modulo `4` with the bases `1, 3`: the base `1` passes, but
`3 ^ 3 = 3 ≠ 1`, so the output is ⸢composite⸣. -/
theorem fermatTest_four : Nat.fermatTest 4 [⟨1, by decide⟩, ⟨3, by decide⟩] = false := by
  simp only [Nat.fermatTest, npowBinRec_eq_pow]
  decide

/-- `nt-con-fermat-primality-test` on the composite `341 = 11 · 31` with the base `2`:
`2 ^ 340 = 1` in `ℤ/341ℤ`, so the output is ⸢maybe prime⸣ although `341` is not prime. -/
theorem fermatTest_three_hundred_forty_one :
    Nat.fermatTest 341 [⟨2, by decide⟩] = true ∧ ¬Nat.Prime 341 := by
  have h2 : (2 : ZMod 341) ^ (341 - 1) = 1 := by
    rw [show 341 - 1 = 10 * 34 by rfl, pow_mul, show (2 : ZMod 341) ^ 10 = 1 by decide, one_pow]
  refine ⟨?_, fun h => ?_⟩
  · simp only [Nat.fermatTest, npowBinRec_eq_pow, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]
    exact h2
  · have := h.eq_one_or_self_of_dvd 11 (by norm_num)
    omega

/-- Degenerate case for `nt-con-fermat-primality-test`: with no bases (`k = 0` rounds) the output
is ⸢maybe prime⸣, for every `n`. -/
theorem fermatTest_nil (n : ℕ) : Nat.fermatTest n [] = true :=
  rfl

/-- Degenerate case for `nt-con-fermat-primality-test`: for `n = 1` there is no nonzero class, so
every list of bases is empty and the output is ⸢maybe prime⸣. -/
theorem fermatTest_one (αs : List {α : ZMod 1 // α ≠ 0}) : Nat.fermatTest 1 αs = true := by
  cases αs with
  | nil => rfl
  | cons α _ => exact absurd (Subsingleton.elim _ _) α.2

/-- `nt-con-euler-s-criterion-test-for-quadratic-residues` modulo `11`: `3 = 5²` is reported a
square, `2` is not (`2 ^ 5 = 10`). -/
theorem eulerCriterionTest_eleven :
    ZMod.eulerCriterionTest 11 (ZMod.unitOfCoprime 3 (by norm_num)) = true ∧
      ZMod.eulerCriterionTest 11 (ZMod.unitOfCoprime 2 (by norm_num)) = false := by
  simp only [ZMod.eulerCriterionTest, ZMod.coe_unitOfCoprime, npowBinRec_eq_pow]
  decide

/-- Agreement for `nt-con-euler-s-criterion-test-for-quadratic-residues` with Mathlib's Euler
criterion: for an odd prime `p`, the test answers `true` on `α ∈ ℤ_p^*` iff `α` is a square of a
unit. -/
theorem eulerCriterionTest_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (α : (ZMod p)ˣ) :
    ZMod.eulerCriterionTest p α = true ↔ ∃ y : (ZMod p)ˣ, y ^ 2 = α := by
  have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  rw [ZMod.eulerCriterionTest, decide_eq_true_iff, npowBinRec_eq_pow,
    ← Units.val_pow_eq_pow_val, Units.val_eq_one, ZMod.euler_criterion_units,
    show (p - 1) / 2 = p / 2 by omega]

/-- Degenerate case for `nt-con-euler-s-criterion-test-for-quadratic-residues`: for `p = 2` the
exponent `(2 − 1)/2` is `0`, and the only unit, `1 = 1²`, is reported a square. -/
theorem eulerCriterionTest_two (α : (ZMod 2)ˣ) : ZMod.eulerCriterionTest 2 α = true :=
  rfl

end PrimitiveRootElementarySanity

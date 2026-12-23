/-
Lemmas on the colours at a level and on the scalars `λ_c`.
-/
import Canon.QuantumRep.Colour
import Canon.Lemmas.QuantumRep.RootSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Lemmas on colours and their scalars

Membership and cardinality of `QuantumRep.colours` and `QuantumRep.evenColours`, and the
properties of `QuantumRep.peripheralValue`: dependence on `A ^ 2` only, the mirror symmetry at a
root of unity, injectivity on the colours of a level, and the closed form `-2 cos (π (c + 1) / r)`
at the standard root of unity; then the first properties of the twists `QuantumRep.twistValue`.
-/

namespace QuantumRep

/-! ### The sets of colours -/

/-- `c` is a colour at level `r` iff `c ≤ r - 2`, written without subtraction. -/
theorem mem_colours {r c : ℕ} : c ∈ colours r ↔ c + 2 ≤ r := by
  rw [colours, Finset.mem_range]
  omega

/-- There are `r - 1` colours at level `r`. -/
theorem card_colours (r : ℕ) : (colours r).card = r - 1 := by
  rw [colours, Finset.card_range]

/-- The mirror `c ↦ r - 2 - c` preserves the colours at level `r`. -/
theorem mirror_mem_colours {r c : ℕ} (hc : c ∈ colours r) : r - 2 - c ∈ colours r := by
  rw [mem_colours] at hc ⊢
  omega

/-- `c` is an even colour at level `r` iff it is even and `c ≤ r - 2`. -/
theorem mem_evenColours {r c : ℕ} : c ∈ evenColours r ↔ Even c ∧ c + 2 ≤ r := by
  rw [evenColours, Finset.mem_filter, mem_colours, and_comm]

/-- For odd `r` the even colours are the even numbers up to `r - 3`. -/
theorem mem_evenColours_of_odd {r c : ℕ} (hr : Odd r) :
    c ∈ evenColours r ↔ Even c ∧ c + 3 ≤ r := by
  rw [mem_evenColours]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    obtain ⟨a, rfl⟩ := hc
    obtain ⟨m, rfl⟩ := hr
    omega
  · rintro ⟨hc, h⟩
    exact ⟨hc, by omega⟩

/-- The even colours at level `2 * m + 1` are the doubles of `0, …, m - 1`. -/
theorem evenColours_two_mul_add_one (m : ℕ) :
    evenColours (2 * m + 1) = (Finset.range m).image fun i => 2 * i := by
  ext c
  rw [mem_evenColours, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨a, Finset.mem_range.2 (by omega), by omega⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, by omega⟩, by omega⟩

/-- For odd `r` there are `(r - 1) / 2` even colours. -/
theorem card_evenColours_of_odd {r : ℕ} (hr : Odd r) : (evenColours r).card = (r - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hr
  rw [evenColours_two_mul_add_one, Finset.card_image_of_injective _ fun a b h => by
    simpa using h, Finset.card_range]
  omega

/-- For odd `r`, of a colour `c` and its mirror `r - 2 - c` exactly one is even. -/
theorem mem_evenColours_iff_mirror_not_mem {r c : ℕ} (hr : Odd r) (hc : c ∈ colours r) :
    c ∈ evenColours r ↔ r - 2 - c ∉ evenColours r := by
  rw [mem_colours] at hc
  rw [mem_evenColours, mem_evenColours]
  obtain ⟨m, rfl⟩ := hr
  have h1 : Even (2 * m + 1 - 2 - c) ↔ ¬ Even c := by
    rw [Nat.even_sub (by omega), Nat.even_sub (by omega)]
    simp
  rw [h1]
  constructor
  · rintro ⟨h, -⟩ ⟨h', -⟩
    exact h' h
  · intro h
    refine ⟨?_, hc⟩
    by_contra hne
    exact h ⟨hne, by omega⟩

/-! ### The scalars -/

variable {K : Type*} [Field K]

/-- `λ_c` in terms of `q = A ^ 2`: it is `-(q ^ (c + 1) + q⁻¹ ^ (c + 1))`. -/
theorem peripheralValue_eq_sq (A : K) (c : ℕ) :
    peripheralValue A c = -((A ^ 2) ^ (c + 1) + (A ^ 2)⁻¹ ^ (c + 1)) := by
  rw [peripheralValue, ← inv_pow A 2, ← pow_mul, ← pow_mul, mul_add, mul_one]

/-- At the colour `0` the scalar is the value `-(A ^ 2 + A⁻¹ ^ 2)` of a trivial loop. -/
theorem peripheralValue_zero (A : K) : peripheralValue A 0 = -(A ^ 2 + A⁻¹ ^ 2) := by
  simp [peripheralValue]

/-- `λ_c` is unchanged when `A` is replaced by `A⁻¹`. -/
theorem peripheralValue_inv (A : K) (c : ℕ) : peripheralValue A⁻¹ c = peripheralValue A c := by
  rw [peripheralValue, peripheralValue, inv_inv, add_comm]

/-- `λ_c` is unchanged when `A` is replaced by `-A`. -/
theorem peripheralValue_neg (A : K) (c : ℕ) : peripheralValue (-A) c = peripheralValue A c := by
  have h : Even (2 * c + 2) := ⟨c + 1, by ring⟩
  rw [peripheralValue, peripheralValue, inv_neg, h.neg_pow, h.neg_pow]

/-- `λ_c = -C_{c+1}(A ^ 2 + A⁻¹ ^ 2)`, where `C_n` is the Chebyshev polynomial with
`C_n(x + x⁻¹) = x ^ n + x⁻¹ ^ n`. -/
theorem peripheralValue_eq_chebyshev {A : K} (hA : A ≠ 0) (c : ℕ) :
    peripheralValue A c = -(Polynomial.Chebyshev.C K (c + 1 : ℕ)).eval (A ^ 2 + A⁻¹ ^ 2) := by
  have key : ∀ n : ℕ, (Polynomial.Chebyshev.C K (n : ℕ)).eval (A ^ 2 + A⁻¹ ^ 2) =
      (A ^ 2) ^ n + (A⁻¹ ^ 2) ^ n ∧
      (Polynomial.Chebyshev.C K ((n : ℕ) + 1 : ℕ)).eval (A ^ 2 + A⁻¹ ^ 2) =
      (A ^ 2) ^ (n + 1) + (A⁻¹ ^ 2) ^ (n + 1) := by
    have hmul : A ^ 2 * A⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hA, one_pow]
    intro n
    induction n with
    | zero =>
      constructor
      · simp
        norm_num
      · simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := Polynomial.Chebyshev.C_add_two K (n : ℤ)
      have h' : (Polynomial.Chebyshev.C K ((n + 1 : ℕ) + 1 : ℕ)) =
          Polynomial.X * Polynomial.Chebyshev.C K ((n : ℕ) + 1 : ℕ) -
            Polynomial.Chebyshev.C K (n : ℕ) := by
        push_cast
        rw [← h]
        congr 1
      rw [h', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2]
      linear_combination ((A ^ 2) ^ n + (A⁻¹ ^ 2) ^ n) * hmul
  rw [peripheralValue_eq_sq, (key c).2, inv_pow A 2]

/-- Mirror symmetry: if `A ^ n = 1` with `n` even, the colours `c` and `n / 2 - 2 - c` have the
same scalar. -/
theorem peripheralValue_mirror {A : K} {m : ℕ} (hA : A ^ (2 * m) = 1) {c : ℕ} (hc : c + 2 ≤ m) :
    peripheralValue A (m - 2 - c) = peripheralValue A c := by
  have h := rootSum_mirror hA (e := 2 * c + 2) (by omega)
  have he : 2 * m - (2 * c + 2) = 2 * (m - 2 - c) + 2 := by omega
  rw [he] at h
  rw [peripheralValue, peripheralValue, h]

/-- The scalars `λ_c` of the colours at level `r` are pairwise distinct when `A` is a primitive
`4 * r`-th root of unity. -/
theorem peripheralValue_injOn_colours {A : K} {r : ℕ} (hA : IsPrimitiveRoot A (4 * r)) :
    Set.InjOn (peripheralValue A) (colours r) := by
  intro c hc c' hc' h
  rw [Finset.mem_coe, mem_colours] at hc hc'
  exact rootSum_inj_of_four_mul hA hc hc' (neg_injective h)

/-- The scalars `λ_c` of the even colours at an odd level `r` are pairwise distinct when `A` is a
primitive `2 * r`-th root of unity. -/
theorem peripheralValue_injOn_evenColours {A : K} {r : ℕ} (hr : Odd r)
    (hA : IsPrimitiveRoot A (2 * r)) : Set.InjOn (peripheralValue A) (evenColours r) := by
  intro c hc c' hc' h
  rw [Finset.mem_coe, mem_evenColours_of_odd hr] at hc hc'
  exact rootSum_inj_of_two_mul_odd hr hA hc.1 hc'.1 hc.2 hc'.2 (neg_injective h)

/-- At a root of unity `A` of odd order `N` the scalars `λ_c`, `c ≤ (N - 3) / 2`, are pairwise
distinct. -/
theorem peripheralValue_injOn_of_odd_order {A : K} {N : ℕ} (hN : Odd N)
    (hA : IsPrimitiveRoot A N) : Set.InjOn (peripheralValue A) (Finset.range ((N - 1) / 2)) := by
  intro c hc c' hc' h
  rw [Finset.mem_coe, Finset.mem_range] at hc hc'
  obtain ⟨m, rfl⟩ := hN
  have hsum : ¬ 2 * m + 1 ∣ (2 * c + 2) + (2 * c' + 2) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : (2 * m + 1) * 2 ≤ (2 * m + 1) * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have := pow_add_inv_pow_inj hA (e := 2 * c + 2) (e' := 2 * c' + 2) (by omega) (by omega) hsum
    (neg_injective h)
  omega

/-- At `A = exp (π i / (2 r))`, a primitive `4 * r`-th root of unity, the scalar of the colour `c`
is `-2 cos (π (c + 1) / r)`. -/
theorem peripheralValue_exp (r c : ℕ) :
    peripheralValue (Complex.exp (Real.pi * Complex.I / (2 * r))) c =
      -(2 * Real.cos (Real.pi * (c + 1) / r) : ℝ) := by
  rw [peripheralValue, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [Complex.cos]
  congr 1
  have h1 : ((2 * (c : ℂ) + 2) * (Real.pi * Complex.I / (2 * r))) =
      (Real.pi * (c + 1) / r) * Complex.I := by ring
  have h2 : ((2 * (c : ℂ) + 2) * -(Real.pi * Complex.I / (2 * r))) =
      -(Real.pi * (c + 1) / r) * Complex.I := by ring
  rw [h1, h2]
  ring

/-! ### The twists -/

/-- The twist of the colour 0 is 1. -/
theorem twistValue_zero {K : Type*} [Field K] (A : K) : twistValue A 0 = 1 := by
  simp [twistValue]

/-- The twist of the colour 1 is `-A ^ 3`. -/
theorem twistValue_one {K : Type*} [Field K] (A : K) : twistValue A 1 = -A ^ 3 := by
  simp [twistValue]

/-- Passing from the colour `c` to `c + 1` multiplies the twist by `-A ^ (2 * c + 3)`. -/
theorem twistValue_succ {K : Type*} [Field K] (A : K) (c : ℕ) :
    twistValue A (c + 1) = -A ^ (2 * c + 3) * twistValue A c := by
  have h : (c + 1) * (c + 1 + 2) = (2 * c + 3) + c * (c + 2) := by ring
  rw [twistValue, twistValue, h, pow_add, pow_succ]
  ring

/-- The twist at `A⁻¹` is the inverse of the twist at `A`. -/
theorem twistValue_inv {K : Type*} [Field K] (A : K) (c : ℕ) :
    twistValue A⁻¹ c = (twistValue A c)⁻¹ := by
  rw [twistValue, twistValue, mul_inv, inv_pow, ← inv_pow (-1 : K), inv_neg_one]

/-- The twist is `A ^ (c * (c + 2))` up to the sign `(-1) ^ c`; replacing `A` by `-A` removes
that sign. -/
theorem twistValue_neg {K : Type*} [Field K] (A : K) (c : ℕ) :
    twistValue (-A) c = A ^ (c * (c + 2)) := by
  have h : ((-1 : K)) ^ (c * (c + 2)) = (-1) ^ c := by
    rcases Nat.even_or_odd c with hc | hc
    · rw [hc.neg_one_pow, (hc.mul_right _).neg_one_pow]
    · rw [hc.neg_one_pow, (hc.mul (by simpa using hc.add_even even_two)).neg_one_pow]
  rw [twistValue, neg_pow A, h, ← mul_assoc, ← mul_pow]
  simp

/-- The twists are units as soon as `A` is not zero. -/
theorem twistValue_ne_zero {K : Type*} [Field K] {A : K} (hA : A ≠ 0) (c : ℕ) :
    twistValue A c ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hA)

/-- If `A ^ N = 1` the twists are `2 * N`-th roots of unity. -/
theorem twistValue_pow_eq_one {K : Type*} [Field K] {A : K} {N : ℕ} (hA : A ^ N = 1) (c : ℕ) :
    twistValue A c ^ (2 * N) = 1 := by
  rw [twistValue, mul_pow, ← pow_mul, ← pow_mul, mul_comm c (2 * N), mul_comm (c * (c + 2)),
    mul_assoc 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, mul_comm 2, mul_assoc, pow_mul, hA,
    one_pow]

end QuantumRep

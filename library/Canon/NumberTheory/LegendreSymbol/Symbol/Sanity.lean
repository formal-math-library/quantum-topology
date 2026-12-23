/-
Tests for `NumberTheory.legendreSymbol`.
-/
import Canon.NumberTheory.LegendreSymbol.Symbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Tests for the Legendre symbol by cases

* the three cases, read off one at a time, and the link with squares in `ZMod p`;
* agreement with Mathlib's `legendreSym` at every prime;
* the values `(1 | 5), …, (5 | 5)` and a few others, among them a residue that is not a perfect
  square and a multiple of the prime other than the prime itself;
* first properties at an odd prime: Euler's criterion, multiplicativity, dependence on the
  residue class only, the values at `-1` and `2`, the number of square roots, and the law of
  quadratic reciprocity.
-/

namespace LegendreSymbolSanity

open NumberTheory

/-- The symbol vanishes exactly at the multiples of `p`. -/
theorem legendreSymbol_eq_zero_iff (p : ℕ) (a : ℤ) : legendreSymbol p a = 0 ↔ (p : ℤ) ∣ a := by
  unfold legendreSymbol
  by_cases h1 : (p : ℤ) ∣ a
  · simp [h1]
  · by_cases h2 : ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]
    · simp [h1, h2]
    · simp [h1, h2]

/-- The symbol is `1` exactly at the quadratic residues prime to the modulus. -/
theorem legendreSymbol_eq_one_iff (p : ℕ) (a : ℤ) :
    legendreSymbol p a = 1 ↔ ¬ (p : ℤ) ∣ a ∧ ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p] := by
  unfold legendreSymbol
  by_cases h1 : (p : ℤ) ∣ a
  · simp [h1]
  · by_cases h2 : ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]
    · simp [h1, h2]
    · simp [h1, h2]

/-- The symbol is `-1` exactly at the quadratic nonresidues. -/
theorem legendreSymbol_eq_neg_one_iff (p : ℕ) (a : ℤ) :
    legendreSymbol p a = -1 ↔ ¬ (p : ℤ) ∣ a ∧ ¬ ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p] := by
  unfold legendreSymbol
  by_cases h1 : (p : ℤ) ∣ a
  · simp [h1]
  · by_cases h2 : ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]
    · simp [h1, h2]
    · simp [h1, h2]

/-- The symbol takes no value other than `0`, `1` and `-1`. -/
theorem legendreSymbol_trichotomy (p : ℕ) (a : ℤ) :
    legendreSymbol p a = 0 ∨ legendreSymbol p a = 1 ∨ legendreSymbol p a = -1 := by
  unfold legendreSymbol
  by_cases h1 : (p : ℤ) ∣ a
  · simp [h1]
  · by_cases h2 : ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]
    · simp [h1, h2]
    · simp [h1, h2]

/-- Being congruent modulo `p` to the square of an integer is being a square in `ZMod p`. -/
theorem exists_modEq_sq_iff_isSquare (p : ℕ) [NeZero p] (a : ℤ) :
    (∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]) ↔ IsSquare (a : ZMod p) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(b : ZMod p), ?_⟩
    rw [← pow_two, ← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff a (b ^ 2) p).mpr hb
  · rintro ⟨r, hr⟩
    refine ⟨(ZMod.val r : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, hr]
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two]

/-- At a prime `p` the symbol by cases is Mathlib's Legendre symbol. -/
theorem legendreSymbol_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSymbol p a = legendreSym p a := by
  by_cases h0 : (p : ℤ) ∣ a
  · rw [(legendreSymbol_eq_zero_iff p a).mpr h0, eq_comm, legendreSym.eq_zero_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h0
  · have h0' : (a : ZMod p) ≠ 0 := fun h => h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    by_cases h1 : ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p]
    · rw [(legendreSymbol_eq_one_iff p a).mpr ⟨h0, h1⟩, eq_comm, legendreSym.eq_one_iff p h0']
      exact (exists_modEq_sq_iff_isSquare p a).mp h1
    · rw [(legendreSymbol_eq_neg_one_iff p a).mpr ⟨h0, h1⟩, eq_comm,
        legendreSym.eq_neg_one_iff p]
      exact fun h => h1 ((exists_modEq_sq_iff_isSquare p a).mpr h)

/-! ### Values -/

/-- `(1 | 5) = 1`. -/
theorem legendreSymbol_five_one : legendreSymbol 5 1 = 1 :=
  (legendreSymbol_eq_one_iff 5 1).mpr ⟨by decide, 1, by decide⟩

/-- `(2 | 5) = -1`: the squares modulo `5` are `0`, `1` and `4`. -/
theorem legendreSymbol_five_two : legendreSymbol 5 2 = -1 := by
  refine (legendreSymbol_eq_neg_one_iff 5 2).mpr ⟨by decide, fun h => ?_⟩
  have h2 : IsSquare ((2 : ℤ) : ZMod 5) := (exists_modEq_sq_iff_isSquare 5 2).mp h
  revert h2
  decide

/-- `(3 | 5) = -1`. -/
theorem legendreSymbol_five_three : legendreSymbol 5 3 = -1 := by
  refine (legendreSymbol_eq_neg_one_iff 5 3).mpr ⟨by decide, fun h => ?_⟩
  have h2 : IsSquare ((3 : ℤ) : ZMod 5) := (exists_modEq_sq_iff_isSquare 5 3).mp h
  revert h2
  decide

/-- `(4 | 5) = 1`. -/
theorem legendreSymbol_five_four : legendreSymbol 5 4 = 1 :=
  (legendreSymbol_eq_one_iff 5 4).mpr ⟨by decide, 2, by decide⟩

/-- `(5 | 5) = 0`. -/
theorem legendreSymbol_five_five : legendreSymbol 5 5 = 0 :=
  (legendreSymbol_eq_zero_iff 5 5).mpr (by decide)

/-- `(10 | 5) = 0`: a multiple of the prime that does not divide the prime. -/
theorem legendreSymbol_five_ten : legendreSymbol 5 10 = 0 :=
  (legendreSymbol_eq_zero_iff 5 10).mpr (by decide)

/-- `(2 | 7) = 1`: `2` is no perfect square, but `2 ≡ 3 ^ 2` modulo `7`. -/
theorem legendreSymbol_seven_two : legendreSymbol 7 2 = 1 :=
  (legendreSymbol_eq_one_iff 7 2).mpr ⟨by decide, 3, by decide⟩

/-- `(-1 | 3) = -1`, while `(-1 | 5) = 1`. -/
theorem legendreSymbol_neg_one_three_five :
    legendreSymbol 3 (-1) = -1 ∧ legendreSymbol 5 (-1) = 1 := by
  refine ⟨(legendreSymbol_eq_neg_one_iff 3 (-1)).mpr ⟨by decide, fun h => ?_⟩,
    (legendreSymbol_eq_one_iff 5 (-1)).mpr ⟨by decide, 2, by decide⟩⟩
  have h2 : IsSquare (((-1 : ℤ) : ℤ) : ZMod 3) := (exists_modEq_sq_iff_isSquare 3 (-1)).mp h
  revert h2
  decide

/-! ### Properties at a prime -/

/-- Euler's criterion: `(a | p) ≡ a ^ ((p - 1) / 2)` modulo an odd prime `p` (for odd `p`,
`p / 2 = (p - 1) / 2`). -/
theorem legendreSymbol_modEq_pow (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSymbol p a ≡ a ^ (p / 2) [ZMOD p] := by
  rw [legendreSymbol_eq_legendreSym, ← ZMod.intCast_eq_intCast_iff, legendreSym.eq_pow]
  push_cast
  rfl

/-- The symbol is multiplicative in its upper argument. -/
theorem legendreSymbol_mul (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    legendreSymbol p (a * b) = legendreSymbol p a * legendreSymbol p b := by
  simp only [legendreSymbol_eq_legendreSym, legendreSym.mul]

/-- The symbol depends only on the residue class of its upper argument; this holds for every
modulus. -/
theorem legendreSymbol_congr (p : ℕ) {a b : ℤ} (h : a ≡ b [ZMOD p]) :
    legendreSymbol p a = legendreSymbol p b := by
  have h1 : (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, h.eq]
  have h2 : (∃ c : ℤ, a ≡ c ^ 2 [ZMOD p]) ↔ ∃ c : ℤ, b ≡ c ^ 2 [ZMOD p] :=
    ⟨fun ⟨c, hc⟩ => ⟨c, h.symm.trans hc⟩, fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩⟩
  rcases legendreSymbol_trichotomy p a with ha | ha | ha
  · rw [ha, eq_comm, legendreSymbol_eq_zero_iff, ← h1, ← legendreSymbol_eq_zero_iff, ha]
  · rw [ha, eq_comm, legendreSymbol_eq_one_iff, ← h1, ← h2, ← legendreSymbol_eq_one_iff, ha]
  · rw [ha, eq_comm, legendreSymbol_eq_neg_one_iff, ← h1, ← h2, ← legendreSymbol_eq_neg_one_iff,
      ha]

/-- The first supplement: `(-1 | p) = (-1) ^ ((p - 1) / 2)` for an odd prime `p`. -/
theorem legendreSymbol_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSymbol p (-1) = (-1) ^ (p / 2) := by
  rw [legendreSymbol_eq_legendreSym, legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow
    ((Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp)]

/-- The second supplement: for an odd prime `p`, `(2 | p)` is `1` if `p ≡ ±1` modulo `8` and
`-1` otherwise; this is the value of `(-1) ^ ((p ^ 2 - 1) / 8)`. -/
theorem legendreSymbol_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSymbol p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp
  rw [legendreSymbol_eq_legendreSym, legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega)]

/-- The number of square roots of `a` modulo an odd prime `p` is `(a | p) + 1`. -/
theorem card_sqrts_eq_legendreSymbol_add_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) :
    (({x : ZMod p | x ^ 2 = a} : Set (ZMod p)).toFinset.card : ℤ) = legendreSymbol p a + 1 := by
  rw [legendreSymbol_eq_legendreSym, legendreSym.card_sqrts p hp a]

/-- The law of quadratic reciprocity for distinct odd primes. -/
theorem legendreSymbol_quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSymbol q p * legendreSymbol p q = (-1) ^ (p / 2 * (q / 2)) := by
  rw [legendreSymbol_eq_legendreSym, legendreSymbol_eq_legendreSym,
    legendreSym.quadratic_reciprocity hp hq hpq]

end LegendreSymbolSanity

import Canon.NumberTheory.NumberField.QuadraticVolume
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.Simproc.Factors

open ZMod

namespace NumberField

/-- Known discriminants: `ℚ(i)` has `-4`, `ℚ(√−3)` has `-3`, `ℚ(√5)` has `5`, `ℚ(√2)` has `8`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem quadraticFieldDiscr_values :
    quadraticFieldDiscr (-1) = -4 ∧ quadraticFieldDiscr (-3) = -3 ∧
      quadraticFieldDiscr 5 = 5 ∧ quadraticFieldDiscr 2 = 8 := by
  norm_num [quadraticFieldDiscr]

/-- Every value is congruent to `0` or `1` mod `4`, as a discriminant must be.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem quadraticFieldDiscr_mod_four (d : ℤ) :
    quadraticFieldDiscr d % 4 = 0 ∨ quadraticFieldDiscr d % 4 = 1 := by
  unfold quadraticFieldDiscr
  split_ifs <;> omega

/-- Degenerate case `d = 1`: `ℚ(√1) = ℚ`, whose discriminant is `1`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem quadraticFieldDiscr_one : quadraticFieldDiscr 1 = 1 := by
  norm_num [quadraticFieldDiscr]

/-- The Gaussian field `ℚ(√−1)` has `D = 4`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem imagQuadraticFieldDiscr_one : imagQuadraticFieldDiscr 1 = 4 := by
  norm_num [imagQuadraticFieldDiscr, quadraticFieldDiscr]

/-- `D = 3, 8, 7, 20` for `d = 3, 2, 7, 5` (`D = d` exactly when `d ≡ 3 mod 4`).
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem imagQuadraticFieldDiscr_values :
    imagQuadraticFieldDiscr 3 = 3 ∧ imagQuadraticFieldDiscr 2 = 8 ∧
      imagQuadraticFieldDiscr 7 = 7 ∧ imagQuadraticFieldDiscr 5 = 20 := by
  norm_num [imagQuadraticFieldDiscr, quadraticFieldDiscr]

/-- The source's `D` is positive for every `d ≥ 1`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem imagQuadraticFieldDiscr_pos (d : ℕ) (hd : 1 ≤ d) : 0 < imagQuadraticFieldDiscr d := by
  unfold imagQuadraticFieldDiscr quadraticFieldDiscr
  split_ifs <;> omega

end NumberField

open NumberField

/-- For `D = 4` (`d = 1`) and an odd prime `p`, `(−4/p) = 1` iff `p ≡ 1 (mod 4)`.
Catalogue: qt-def-kronecker-symbol. -/
theorem kroneckerSym_quadraticFieldDiscr_neg_one_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerSym (quadraticFieldDiscr (-1)) p = 1 ↔ p % 4 = 1 := by
  have := Fact.mk hp
  have hq : quadraticFieldDiscr (-1) = -4 := by norm_num [quadraticFieldDiscr]
  have hleg : kroneckerSym (-4) p = legendreSym p (-4) := by
    simp [kroneckerSym, hp.ne_zero, Nat.primeFactorsList_prime hp, hp2]
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h2 : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
  have h4 : legendreSym p (-4) = χ₄ p := by
    have : (-4 : ℤ) = -1 * 2 ^ 2 := by norm_num
    rw [this, legendreSym.mul, legendreSym.sq_one' p h2, mul_one, legendreSym.at_neg_one hp2]
  rw [hq, hleg, h4]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · simp [χ₄_nat_one_mod_four h, h]
  · rw [χ₄_nat_three_mod_four h]
    simp [h]

/-- The factor at `2`: `(−3/2) = −1` (`−3 ≡ 5 mod 8`), `(−7/2) = 1` (`−7 ≡ 1 mod 8`),
`(−4/2) = 0`, and for a non-discriminant `(3/2) = −1` (`3 ≡ 3 mod 8`).
Catalogue: qt-def-kronecker-symbol. -/
theorem kroneckerSym_two_values :
    kroneckerSym (-3) 2 = -1 ∧ kroneckerSym (-7) 2 = 1 ∧ kroneckerSym (-4) 2 = 0 ∧
      kroneckerSym 3 2 = -1 := by
  have h2 (a : ℤ) : kroneckerSym a 2 = χ₈ a := by
    simp [kroneckerSym, Nat.primeFactorsList_prime Nat.prime_two]
  simp only [h2, χ₈_int_eq_if_mod_eight]
  norm_num

/-- Multiplicativity with multiplicity: `(−3/14) = (−3/2)(−3/7) = −1` and
`(−3/28) = (−3/2)²(−3/7) = 1`.
Catalogue: qt-def-kronecker-symbol. -/
theorem kroneckerSym_neg_three_composite :
    kroneckerSym (-3) 14 = -1 ∧ kroneckerSym (-3) 28 = 1 := by
  have h3 : ((-3 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hsq : ((-3 : ℤ) : ZMod 7) = 2 * 2 := by decide
  have h7 : @legendreSym 7 ⟨by norm_num⟩ (-3) = 1 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [legendreSym.eq_one_iff 7 h3]
    exact ⟨2, hsq⟩
  have h8' : χ₈ (-3 : ZMod 8) = -1 := by decide
  constructor
  · rw [kroneckerSym, if_neg (by norm_num)]
    simp only [Nat.primeFactorsList_ofNat]
    simp [h7, h8']
  · rw [kroneckerSym, if_neg (by norm_num)]
    simp only [Nat.primeFactorsList_ofNat]
    simp [h7, h8']

/-- Degenerate cases: `(a/1) = 1` for every `a`; `(−4/0) = 0` and `(−1/0) = 1`.
Catalogue: qt-def-kronecker-symbol. -/
theorem kroneckerSym_one_zero :
    (∀ a : ℤ, kroneckerSym a 1 = 1) ∧ kroneckerSym (-4) 0 = 0 ∧ kroneckerSym (-1) 0 = 1 := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp [kroneckerSym]

/-- What this statement does NOT show: that `CyclotomicField 3 ℚ` is the quadratic field `ℚ(√−3)`. Two
integers are equated; no field is identified with `ℚ(√−3)`. The second conjunct (by unfolding and
`decide`) would hold for any definition with the value `-3` at `-3`. The statement is ONE point of ONE
branch, `d % 4 = 1`; the `else` branch of `quadraticFieldDiscr` is never met.
What it shows: a closed member of `quadraticFieldDiscr` against Mathlib's field discriminant: the
discriminant `NumberField.discr` of the third cyclotomic field over `ℚ`
(`IsCyclotomicExtension.Rat.discr_prime` at `p = 3`) is the value of `quadraticFieldDiscr` at `-3`,
and that value is `-3`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem discr_cyclotomicField_three_eq_quadraticFieldDiscr :
    NumberField.discr (CyclotomicField 3 ℚ) = NumberField.quadraticFieldDiscr (-3) ∧
      NumberField.quadraticFieldDiscr (-3) = -3 := by
  have hq : NumberField.quadraticFieldDiscr (-3) = -3 := by
    unfold NumberField.quadraticFieldDiscr
    decide
  have hc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
    have h : (DivisionRing.toRatAlgebra : Algebra ℚ (CyclotomicField 3 ℚ)) =
        CyclotomicField.algebra 3 ℚ :=
      Subsingleton.elim _ _
    rw [h]
    infer_instance
  have hd : NumberField.discr (CyclotomicField 3 ℚ) = -3 := by
    have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)]
    norm_num
  exact ⟨hd.trans hq.symm, hq⟩

/-- The second conjunct holds BY CONSTRUCTION (`imagQuadraticFieldDiscr 1` is
`-quadraticFieldDiscr (-1)` by definition): it is no evidence about either definition. The third
conjunct is by unfolding and `decide`. The evidence is the first conjunct only. What this does
NOT show: that `CyclotomicField 4 ℚ` is the Gaussian field `ℚ(i)`: integers are equated, no field
is identified with `ℚ(i)`; and `imagQuadraticFieldDiscr 1 = 4` is not stated here (it is
`imagQuadraticFieldDiscr_one` above). This is ONE point of the branch `4 * d` (a constant `-4`
would pass this check alone; the branch `d % 4 = 1` is not reached here: it is the statement above).
What it shows: a closed member of `quadraticFieldDiscr` against Mathlib's field discriminant: the
discriminant `NumberField.discr` of the fourth cyclotomic field over `ℚ`
(`IsCyclotomicExtension.Rat.discr_prime_pow` at `p = 2`, `k = 2`) is the value of
`quadraticFieldDiscr` at `-1`, which is `-imagQuadraticFieldDiscr 1` and is `-4`.
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
theorem discr_cyclotomicField_four_eq_quadraticFieldDiscr :
    NumberField.discr (CyclotomicField 4 ℚ) = NumberField.quadraticFieldDiscr (-1) ∧
      NumberField.quadraticFieldDiscr (-1) = -NumberField.imagQuadraticFieldDiscr 1 ∧
      NumberField.quadraticFieldDiscr (-1) = -4 := by
  have hq : NumberField.quadraticFieldDiscr (-1) = -4 := by
    unfold NumberField.quadraticFieldDiscr
    decide
  have hi : NumberField.quadraticFieldDiscr (-1) = -NumberField.imagQuadraticFieldDiscr 1 := by
    unfold NumberField.imagQuadraticFieldDiscr
    rw [neg_neg, Nat.cast_one]
  have hc :
      @IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) _ _ DivisionRing.toRatAlgebra := by
    have h : @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ (CyclotomicField.algebra 4 ℚ) :=
      inferInstance
    have e : CyclotomicField.algebra 4 ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rw [e] at h
    exact h
  have hd : NumberField.discr (CyclotomicField 4 ℚ) = -4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) := hc
    have h := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 (CyclotomicField 4 ℚ)
    have h4 : (2 ^ 2 : ℕ).totient = 2 := by decide
    rw [h4] at h
    rw [h]
    norm_num
  refine ⟨?_, hi, hq⟩
  rw [hq]
  exact hd

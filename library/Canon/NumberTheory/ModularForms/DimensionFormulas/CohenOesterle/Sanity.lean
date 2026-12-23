import Canon.NumberTheory.ModularForms.DimensionFormulas.CohenOesterle
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

open CongruenceSubgroup ModularForm DirichletCharacter

noncomputable section

lemma prime_three : Nat.Prime 3 := by norm_num
lemma prime_five : Nat.Prime 5 := by norm_num
lemma prime_seven : Nat.Prime 7 := by norm_num
lemma prime_eleven : Nat.Prime 11 := by norm_num
lemma prime_thirteen : Nat.Prime 13 := by norm_num
lemma prime_seventeen : Nat.Prime 17 := by norm_num

lemma primeFactors_four : Nat.primeFactors 4 = {2} := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]

lemma factorization_four_two : Nat.factorization 4 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

lemma factorization_sixteen_two : Nat.factorization 16 2 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

lemma factorization_twentySeven_three : Nat.factorization 27 3 = 3 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, prime_three.factorization_pow, Finsupp.single_eq_same]

lemma primeFactors_sixtyFive : Nat.primeFactors 65 = {5, 13} := by
  rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    prime_five.primeFactors, prime_thirteen.primeFactors]
  rfl

lemma primeFactors_fifty : Nat.primeFactors 50 = {2, 5} := by
  rw [show (50 : ℕ) = 2 * 5 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.primeFactors_prime_pow (by norm_num) prime_five]
  rfl

lemma factorization_sixtyFive_five : Nat.factorization 65 5 = 1 := by
  rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, prime_five.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

lemma factorization_sixtyFive_thirteen : Nat.factorization 65 13 = 1 := by
  rw [show (65 : ℕ) = 5 * 13 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, prime_thirteen.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

lemma factorization_fifty_two : Nat.factorization 50 2 = 1 := by
  rw [show (50 : ℕ) = 2 * 25 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

lemma factorization_fifty_five : Nat.factorization 50 5 = 2 := by
  rw [show (50 : ℕ) = 2 * 5 ^ 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, prime_five.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

lemma gamma0Index_five : gamma0Index 5 = 6 := by
  norm_num [gamma0Index, prime_five.primeFactors, prime_five.factorization_self]

lemma gamma0Index_thirteen : gamma0Index 13 = 14 := by
  norm_num [gamma0Index, prime_thirteen.primeFactors, prime_thirteen.factorization_self]

lemma gamma0EllipticTwo_eleven : gamma0EllipticTwo 11 = 0 := by
  norm_num [gamma0EllipticTwo, prime_eleven.primeFactors]

lemma gamma0EllipticThree_eleven : gamma0EllipticThree 11 = 0 := by
  norm_num [gamma0EllipticThree, prime_eleven.primeFactors]

lemma gamma0CuspCount_eleven : gamma0CuspCount 11 = 2 := by decide +kernel

lemma gamma1CuspCount_eleven : gamma1CuspCount 11 = 10 := by decide +kernel

lemma gamma1CuspCount_thirteen : gamma1CuspCount 13 = 12 := by decide +kernel

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨prime_five⟩
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨prime_thirteen⟩
instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨prime_seventeen⟩

/-- The quadratic character mod `13` (even: `13 ≡ 1 mod 4`), with values in `ℂ`. -/
def quadChar13 : DirichletCharacter ℂ 13 :=
  (quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic character mod `17` (even: `17 ≡ 1 mod 4`), with values in `ℂ`. -/
def quadChar17 : DirichletCharacter ℂ 17 :=
  (quadraticChar (ZMod 17)).ringHomComp (Int.castRingHom ℂ)

/-- The character mod `5` of order `4` with `2 ↦ i` (odd: `ε(-1) = ε(2)² = -1`), values in `ℂ`. -/
def quartChar5 : DirichletCharacter ℂ 5 where
  toFun x := ![0, 1, Complex.I, -Complex.I, -1] x
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp <;> rfl
  map_nonunit' a ha := by
    obtain rfl : a = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr ha)
    rfl

lemma quadChar13_eight : quadChar13 8 = -1 := by
  have h : quadraticChar (ZMod 13) 8 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by rintro ⟨r, hr⟩; revert r; decide)
  rw [quadChar13, MulChar.ringHomComp_apply, h]
  simp

lemma quadChar17_thirteen : quadChar17 13 = 1 := by
  have h : quadraticChar (ZMod 17) 13 = 1 :=
    (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨8, by decide⟩
  rw [quadChar17, MulChar.ringHomComp_apply, h]
  simp

/-- `µ₀(4) = 2² + 2 = 6`: the index of `Γ₀(4)` (the prime-power factor is `p^r + p^{r-1}`, not
`p + 1` or `φ(p^r)`).
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0Index_four : gamma0Index 4 = 6 := by
  norm_num [gamma0Index, primeFactors_four, factorization_four_two]

/-- `µ₀(11) = 12`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0Index_eleven : gamma0Index 11 = 12 := by
  norm_num [gamma0Index, prime_eleven.primeFactors, prime_eleven.factorization_self]

/-- `µ₀,₂(5) = 1 + (-4/5) = 2`: `Γ₀(5)` has two elliptic points of order `2`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticTwo_five : gamma0EllipticTwo 5 = 2 := by
  norm_num [gamma0EllipticTwo, prime_five.primeFactors]
  rfl

/-- `µ₀,₂(4) = 0` (`4 ∣ N`), although the product `1 + (-4/2)` would be `1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticTwo_four : gamma0EllipticTwo 4 = 0 := by
  simp [gamma0EllipticTwo]

/-- `µ₀,₂(2) = 1 + (-4/2) = 1`: the Kronecker symbol at `2` is `0`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticTwo_two : gamma0EllipticTwo 2 = 1 := by
  norm_num [gamma0EllipticTwo, Nat.prime_two.primeFactors]
  decide

/-- `µ₀,₃(7) = 1 + (-3/7) = 2`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticThree_seven : gamma0EllipticThree 7 = 2 := by
  norm_num [gamma0EllipticThree, prime_seven.primeFactors]
  rfl

/-- `µ₀,₃(3) = 1 + (-3/3) = 1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticThree_three : gamma0EllipticThree 3 = 1 := by
  norm_num [gamma0EllipticThree, prime_three.primeFactors]

/-- `µ₀,₃(9) = 0` (`9 ∣ N`), although `1 + (-3/3) = 1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0EllipticThree_nine : gamma0EllipticThree 9 = 0 := by
  simp [gamma0EllipticThree]

/-- `c₀(9) = φ(1) + φ(3) + φ(1) = 4` (not the number `3` of divisors).
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0CuspCount_nine : gamma0CuspCount 9 = 4 := by decide +kernel

/-- `c₀(4) = 3`. Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0CuspCount_four : gamma0CuspCount 4 = 3 := by decide +kernel

/-- `g₀(1) = 1 + 1/12 - 1/4 - 1/3 - 1/2 = 0`: `X(1)` has genus `0`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0Genus_one : gamma0Genus 1 = 0 := by
  norm_num [gamma0Genus, gamma0Index, gamma0EllipticTwo, gamma0EllipticThree, gamma0CuspCount]

/-- `g₀(11) = 1 + 1 - 0 - 0 - 1 = 1`, matching `dim S₂(Γ₀(11)) = 1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo. -/
theorem CongruenceSubgroup.gamma0Genus_eleven : gamma0Genus 11 = 1 := by
  rw [gamma0Genus, gamma0Index_eleven, gamma0EllipticTwo_eleven, gamma0EllipticThree_eleven,
    gamma0CuspCount_eleven]
  norm_num

/-- `µ₁(5) = φ(5) µ₀(5) / 2 = 12`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1Index_five : gamma1Index 5 = 12 := by
  norm_num [gamma1Index, gamma0Index_five, Nat.totient_prime prime_five]

/-- `µ₁(2) = µ₀(2) = 3`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1Index_two : gamma1Index 2 = 3 := by
  norm_num [gamma1Index, gamma0Index, Nat.prime_two.primeFactors, Nat.prime_two.factorization_self]

/-- `µ₁,₂(5) = 0` although `µ₀,₂(5) = 2`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1EllipticTwo_five : gamma1EllipticTwo 5 = 0 := by
  simp [gamma1EllipticTwo]

/-- `µ₁,₂(2) = µ₀,₂(2) = 1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1EllipticTwo_two : gamma1EllipticTwo 2 = 1 := by
  rw [gamma1EllipticTwo, if_neg (by norm_num), gamma0EllipticTwo_two]

/-- `µ₁,₃(7) = 0` although `µ₀,₃(7) = 2`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1EllipticThree_seven : gamma1EllipticThree 7 = 0 := by
  simp [gamma1EllipticThree]

/-- `µ₁,₃(3) = µ₀,₃(3) = 1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1EllipticThree_three : gamma1EllipticThree 3 = 1 := by
  rw [gamma1EllipticThree, if_neg (by norm_num), gamma0EllipticThree_three]

/-- `c₁(4) = 3`, the special value (the general formula would give `⌊5/2⌋ = 2`).
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1CuspCount_four : gamma1CuspCount 4 = 3 := by decide +kernel

/-- `c₁(5) = (φ(1)φ(5) + φ(5)φ(1))/2 = 4`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1CuspCount_five : gamma1CuspCount 5 = 4 := by decide +kernel

/-- `g₁(5) = 1 + 1 - 0 - 0 - 2 = 0`: `X₁(5)` has genus `0`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1Genus_five : gamma1Genus 5 = 0 := by
  rw [gamma1Genus, gamma1Index_five, gamma1EllipticTwo_five, gamma1CuspCount_five]
  norm_num [gamma1EllipticThree]

/-- `g₁(11) = 1 + 5 - 0 - 0 - 5 = 1`: `X₁(11)` has genus `1`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1Genus_eleven : gamma1Genus 11 = 1 := by
  rw [gamma1Genus, gamma1CuspCount_eleven]
  norm_num [gamma1Index, gamma1EllipticTwo, gamma1EllipticThree, gamma0Index_eleven,
    Nat.totient_prime prime_eleven]

/-- `g₁(13) = 1 + 7 - 0 - 0 - 6 = 2`: `X₁(13)` has genus `2`.
Catalogue: nt-def-index-elliptic-point-counts-cusp-count-and-genus-formulas-fo-2. -/
theorem CongruenceSubgroup.gamma1Genus_thirteen : gamma1Genus 13 = 2 := by
  rw [gamma1Genus, gamma1CuspCount_thirteen]
  norm_num [gamma1Index, gamma1EllipticTwo, gamma1EllipticThree, gamma0Index_thirteen,
    Nat.totient_prime prime_thirteen]

/-- `λ(2, 4, 1) = 2 + 1 = 3`: at the boundary `2s = r` (even `r`) the first case applies.
Catalogue: nt-def-the-local-factor-p-n-vp-c. -/
theorem ModularForm.cohenOesterleLocalFactor_two_four_one : cohenOesterleLocalFactor 2 4 1 = 3 := by
  norm_num [cohenOesterleLocalFactor, factorization_four_two]

/-- `λ(2, 16, 3) = 2 · 2^{4-3} = 4`: for `2s > r` the exponent is `r - s`.
Catalogue: nt-def-the-local-factor-p-n-vp-c. -/
theorem ModularForm.cohenOesterleLocalFactor_two_sixteen_three :
    cohenOesterleLocalFactor 2 16 3 = 4 := by
  norm_num [cohenOesterleLocalFactor, factorization_sixteen_two]

/-- `λ(3, 27, 1) = 2 · 3^{(3-1)/2} = 6`: odd `r = 3` with `2s ≤ r`.
Catalogue: nt-def-the-local-factor-p-n-vp-c. -/
theorem ModularForm.cohenOesterleLocalFactor_three_twentySeven_one :
    cohenOesterleLocalFactor 3 27 1 = 6 := by
  norm_num [cohenOesterleLocalFactor, factorization_twentySeven_three, Nat.even_iff]

/-- `λ(3, 5, 0) = 1`: the decided value off the source's range `p ∣ N`.
Catalogue: nt-def-the-local-factor-p-n-vp-c. -/
theorem ModularForm.cohenOesterleLocalFactor_three_five_zero :
    cohenOesterleLocalFactor 3 5 0 = 1 := by
  simp [cohenOesterleLocalFactor, Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 5)]

/-- `A₃(7) = {2, 4}`. Catalogue: nt-def-the-set-a3-n. -/
theorem ZMod.cohenOesterleA3_seven : ZMod.cohenOesterleA3 7 = {2, 4} := by
  ext x
  simp only [ZMod.cohenOesterleA3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- `A₃(3) = {1}`: `1` is a root of `x² + x + 1` mod `3` though not a primitive cube root of unity.
Catalogue: nt-def-the-set-a3-n. -/
theorem ZMod.cohenOesterleA3_three : ZMod.cohenOesterleA3 3 = {1} := by
  ext x
  simp only [ZMod.cohenOesterleA3, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert x
  decide

/-- The value `A₄(5) = {2, 3}`. Catalogue: nt-def-the-set-a4-n. -/
theorem ZMod.cohenOesterleA4_five : ZMod.cohenOesterleA4 5 = {2, 3} := by
  ext x
  simp only [ZMod.cohenOesterleA4, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- `A₄(4) = ∅`: `-1` is not a square mod `4`. Catalogue: nt-def-the-set-a4-n. -/
theorem ZMod.cohenOesterleA4_four : ZMod.cohenOesterleA4 4 = ∅ := by
  ext x
  simp only [ZMod.cohenOesterleA4, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  revert x
  decide

/-- For the trivial character mod `5` the algorithm returns `2 = #A₄(5)`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_one_five :
    (1 : DirichletCharacter ℂ 5).sumA4Algorithm = 2 := by
  have hx : a4LocalRoot 5 5 1 = 2 := by decide +kernel
  have h2 : (1 : DirichletCharacter ℂ 5) 2 = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide))
  simp only [sumA4Algorithm, prime_five.primeFactors, Finset.prod_singleton,
    prime_five.factorization_self, hx]
  norm_num [h2]

/-- For the quadratic character mod `13` the algorithm returns `-2 = (5/13) + (8/13)`, the sum over
`A₄(13) = {5, 8}`. Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_quadChar13 : quadChar13.sumA4Algorithm = -2 := by
  have hx : a4LocalRoot 13 13 1 = 8 := by decide +kernel
  simp only [sumA4Algorithm, prime_thirteen.primeFactors, Finset.prod_singleton,
    prime_thirteen.factorization_self, hx]
  norm_num [quadChar13_eight]

/-- For the quadratic character mod `17` the algorithm returns `2 = (4/17) + (13/17)`, the sum over
`A₄(17) = {4, 13}`; starting from the generator `3` (a non-square) instead of `ω = 3⁴` gives `-2`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_quadChar17 : quadChar17.sumA4Algorithm = 2 := by
  have hx : a4LocalRoot 17 17 1 = 13 := by decide +kernel
  simp only [sumA4Algorithm, prime_seventeen.primeFactors, Finset.prod_singleton,
    prime_seventeen.factorization_self, hx]
  norm_num [quadChar17_thirteen]

/-- For every character mod `4` the algorithm returns `0` (`p = 2`, `e = 2`; `A₄(4) = ∅`).
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_four (ε : DirichletCharacter ℂ 4) :
    ε.sumA4Algorithm = 0 := by
  simp [sumA4Algorithm, primeFactors_four, factorization_four_two]

/-- For the trivial character mod `65 = 5 · 13` the algorithm returns `4 = #A₄(65)`
(`A₄(65) = {8, 18, 47, 57}`): two local factors `2`, at roots found with CRT cofactors `13` and `5`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_one_sixtyFive :
    (1 : DirichletCharacter ℂ 65).sumA4Algorithm = 4 := by
  have hx5 : a4LocalRoot 65 5 1 = 27 := by decide +kernel
  have hx13 : a4LocalRoot 65 13 1 = 21 := by decide +kernel
  have h27 : (1 : DirichletCharacter ℂ 65) (27 : ℕ) = 1 :=
    MulChar.one_apply (ZMod.unitOfCoprime 27 (by norm_num)).isUnit
  have h21 : (1 : DirichletCharacter ℂ 65) (21 : ℕ) = 1 :=
    MulChar.one_apply (ZMod.unitOfCoprime 21 (by norm_num)).isUnit
  simp only [sumA4Algorithm, primeFactors_sixtyFive,
    Finset.prod_insert (by decide : 5 ∉ ({13} : Finset ℕ)), Finset.prod_singleton,
    factorization_sixtyFive_five, factorization_sixtyFive_thirteen, hx5, hx13, h27, h21]
  norm_num

/-- At `N = 65` the local roots satisfy the CRT conditions of step (f): `a4LocalRoot 65 5 1` is a
square root of `-1` mod `5` and `≡ 1 (mod 13)`, and `a4LocalRoot 65 13 1` is a square root of `-1`
mod `13` and `≡ 1 (mod 5)`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.a4LocalRoot_sixtyFive :
    ((a4LocalRoot 65 5 1 : ZMod 5) ^ 2 + 1 = 0 ∧ (a4LocalRoot 65 5 1 : ZMod 13) = 1) ∧
      ((a4LocalRoot 65 13 1 : ZMod 13) ^ 2 + 1 = 0 ∧ (a4LocalRoot 65 13 1 : ZMod 5) = 1) := by
  decide +kernel

/-- For the trivial character mod `50 = 2 · 5²` the algorithm returns `2 = #A₄(50)`
(`A₄(50) = {7, 43}`): the factor `1` at `p = 2, e = 1` times `2` at `p = 5, e = 2`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_one_fifty :
    (1 : DirichletCharacter ℂ 50).sumA4Algorithm = 2 := by
  have hx : a4LocalRoot 50 5 2 = 7 := by decide +kernel
  have h7 : (1 : DirichletCharacter ℂ 50) (7 : ℕ) = 1 :=
    MulChar.one_apply (ZMod.unitOfCoprime 7 (by norm_num)).isUnit
  simp only [sumA4Algorithm, primeFactors_fifty,
    Finset.prod_insert (by decide : 2 ∉ ({5} : Finset ℕ)), Finset.prod_singleton,
    factorization_fifty_two, factorization_fifty_five, hx, h7]
  norm_num

/-- For the quartic character mod `5` (`2 ↦ i`) the algorithm, as we read it, returns `0 = ε(2) + ε(3) = i - i`:
here `s = ±i`, a case we do not find in the source, and the factor is `s + s³ = 0`, not `2s`.
Catalogue: nt-con-algorithm-to-compute-x-a4-n-x. -/
theorem DirichletCharacter.sumA4Algorithm_quartChar5 : quartChar5.sumA4Algorithm = 0 := by
  have hx : a4LocalRoot 5 5 1 = 2 := by decide +kernel
  have h2 : quartChar5 (2 : ℕ) = Complex.I := rfl
  simp only [sumA4Algorithm, prime_five.primeFactors, Finset.prod_singleton,
    prime_five.factorization_self, hx, h2]
  norm_num


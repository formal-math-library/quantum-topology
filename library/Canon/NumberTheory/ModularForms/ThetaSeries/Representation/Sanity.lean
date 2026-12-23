import Canon.NumberTheory.ModularForms.ThetaSeries.Representation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Simproc.Divisors
import Mathlib.Tactic.Simproc.Factors

open Complex MvPolynomial BinaryQuadraticForm ModularForm
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace RepresentationSanity

/-- For `Q = x² + y²`, `r(Q, n)` is the sum-of-two-squares count `r₂(n)`.
Catalogue: nt-def-representation-number-of-a-quadratic-form. -/
theorem representationNumber_sumTwoSquares (n : ℕ) :
    QuadraticForm.representationNumber (BinaryQuadraticForm.mk (1 : ℤ) 0 1) n =
      Nat.sumTwoSquaresCount n := by
  unfold QuadraticForm.representationNumber Nat.sumTwoSquaresCount
  refine Nat.card_congr (Equiv.subtypeEquiv (finTwoArrowEquiv ℤ) fun x => ?_)
  simp [BinaryQuadraticForm.mk, sq]

/-- Box bound: an integer with `a² ≤ n < (m + 1)²` lies in `[−m, m]`. -/
lemma mem_Icc_of_sq_le {m n : ℕ} (h : n < (m + 1) ^ 2) (a : ℤ) (ha : a ^ 2 ≤ n) :
    a ∈ Finset.Icc (-(m : ℤ)) m := by
  rw [Finset.mem_Icc, ← abs_le]
  by_contra hc
  have h1 : (m : ℤ) + 1 ≤ |a| := Int.lt_iff_add_one_le.mp (not_le.mp hc)
  have h2 : ((m : ℤ) + 1) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast h
  linarith

/-- Reduction: `r(Q, n)` for a binary form `Q` is the number of `(x, y) ∈ S × S` with
`Q(x, y) = n`, for any finite `S` containing both coordinates of every representation. -/
lemma representationNumber_eq_card (Q : BinaryQuadraticForm ℤ) (n : ℕ) (S : Finset ℤ)
    (hS : ∀ x : Fin 2 → ℤ, Q x = n → x 0 ∈ S ∧ x 1 ∈ S) :
    QuadraticForm.representationNumber Q n =
      ((S ×ˢ S).filter (fun p : ℤ × ℤ => Q ![p.1, p.2] = (n : ℤ))).card := by
  rw [QuadraticForm.representationNumber, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ((finTwoArrowEquiv ℤ).subtypeEquiv fun x => ?_)
  show Q x = (n : ℤ) ↔ (x 0, x 1) ∈ (S ×ˢ S).filter (fun p : ℤ × ℤ => Q ![p.1, p.2] = (n : ℤ))
  rw [Finset.mem_filter, Finset.mem_product]
  have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  dsimp only
  rw [hx]
  exact ⟨fun h => ⟨hS x h, h⟩, fun h => h.2⟩

/-- Degenerate and computation: for `Q = x² + y²`, `r(Q, 0) = 1` (only the zero vector) and
`r(Q, 5) = 8` (`5 = (±1)² + (±2)² = (±2)² + (±1)²`).
Catalogue: nt-def-representation-number-of-a-quadratic-form. -/
theorem representationNumber_sumTwoSquares_zero_five :
    QuadraticForm.representationNumber (BinaryQuadraticForm.mk (1 : ℤ) 0 1) 0 = 1 ∧
      QuadraticForm.representationNumber (BinaryQuadraticForm.mk (1 : ℤ) 0 1) 5 = 8 := by
  constructor
  · rw [representationNumber_eq_card _ 0 (Finset.Icc 0 0)]
    · decide
    · intro x hx
      simp [BinaryQuadraticForm.mk] at hx
      simp only [Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  · rw [representationNumber_eq_card _ 5 (Finset.Icc (-2) 2)]
    · decide
    · intro x hx
      simp [BinaryQuadraticForm.mk] at hx
      refine ⟨mem_Icc_of_sq_le (m := 2) (n := 5) (by norm_num) _ ?_,
        mem_Icc_of_sq_le (m := 2) (n := 5) (by norm_num) _ ?_⟩ <;>
        push_cast <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]

/-- Computation: the form `x² + xy + y²` (coefficient `b` of `xy` not doubled) represents `1`
six times, `(±1, 0)`, `(0, ±1)`, `±(1, −1)`.
Catalogue: nt-def-representation-number-of-a-quadratic-form. -/
theorem representationNumber_hexagonal_one :
    QuadraticForm.representationNumber (BinaryQuadraticForm.mk (1 : ℤ) 1 1) 1 = 6 := by
  rw [representationNumber_eq_card _ 1 (Finset.Icc (-1) 1)]
  · decide
  · intro x hx
    simp [BinaryQuadraticForm.mk] at hx
    simp only [Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + 2 * x 1)]

/-- Characterisation: `ε` is completely multiplicative on positive integers,
`ε(ab) = ε(a) ε(b)` (prime factors counted with multiplicity).
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_mul (D₁ D₂ : ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    genusCharacter D₁ D₂ (a * b) = genusCharacter D₁ D₂ a * genusCharacter D₁ D₂ b := by
  unfold genusCharacter
  rw [((Nat.perm_primeFactorsList_mul ha hb).map _).prod_eq, List.map_append, List.prod_append]

/-- Characterisation: at an odd prime `p`, `ε(p) = χ_{D₂}(p) = (D₂/p)` if `p ∣ D₁` and
`ε(p) = χ_{D₁}(p) = (D₁/p)` otherwise.
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_prime (D₁ D₂ : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    genusCharacter D₁ D₂ p = jacobiSym (if (p : ℤ) ∣ D₁ then D₂ else D₁) p := by
  simp [genusCharacter, Nat.primeFactorsList_prime hp, hp2]

/-- Degenerate: `ε(0) = ε(1) = 1` (the empty product) for all `D₁`, `D₂`.
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_zero_one (D₁ D₂ : ℤ) :
    genusCharacter D₁ D₂ 0 = 1 ∧ genusCharacter D₁ D₂ 1 = 1 := by
  simp [genusCharacter]

/-- Characterisation: for coprime `D₁`, `D₂`, `ε(m) = ±1` for every `m` (every prime factor `p` of
`m` is prime to the discriminant whose symbol is taken there).
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_eq_one_or_neg_one {D₁ D₂ : ℤ} (h : IsCoprime D₁ D₂) (m : ℕ) :
    genusCharacter D₁ D₂ m = 1 ∨ genusCharacter D₁ D₂ m = -1 := by
  rw [← Int.isUnit_iff]
  refine List.prod_isUnit fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hD : ¬ (p : ℤ) ∣ (if (p : ℤ) ∣ D₁ then D₂ else D₁) := by
    split_ifs with h1
    · intro h2
      have := Int.isUnit_iff.1 (h.isUnit_of_dvd' h1 h2)
      have := hpp.two_le
      omega
    · exact h1
  simp only
  generalize (if (p : ℤ) ∣ D₁ then D₂ else D₁) = D at hD
  split_ifs with h2
  · subst h2
    rw [ZMod.χ₈_int_eq_if_mod_eight]
    have : D % 2 ≠ 0 := fun h0 => hD (Int.dvd_of_emod_eq_zero h0)
    split_ifs <;> first | omega | simp
  · rw [Int.isUnit_iff]
    refine jacobiSym.eq_one_or_neg_one ?_
    have hc : Nat.Coprime p D.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hpp).2 fun h' => hD (Int.natCast_dvd.2 h')
    show Nat.gcd D.natAbs (p : ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact hc.symm

/-- Value `ε_{−7,−43}(1) = 1`. -/
lemma gc_one : genusCharacter (-7) (-43) 1 = 1 := by simp [genusCharacter]

lemma gc_three : genusCharacter (-7) (-43) 3 = -1 := by
  rw [genusCharacter_prime _ _ Nat.prime_three (by norm_num)]; norm_num

lemma gc_five : genusCharacter (-7) (-43) 5 = -1 := by
  rw [genusCharacter_prime _ _ Nat.prime_five (by norm_num)]; norm_num

/-- `ε_{−7,−43}(7) = χ_{−43}(7) = −1` (`7 ∣ D₁`, so `χ_{D₂}` is used; `7 ∣ 63 = n`).
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_seven : genusCharacter (-7) (-43) 7 = -1 := by
  rw [genusCharacter_prime _ _ (by norm_num) (by norm_num)]; norm_num

/-- `ε_{−7,−43}(ab) = ε(a) ε(b)` for nonzero numerals `a`, `b`. -/
lemma gc_prod (a b : ℕ) (ha : a ≠ 0 := by norm_num) (hb : b ≠ 0 := by norm_num) :
    genusCharacter (-7) (-43) (a * b) =
      genusCharacter (-7) (-43) a * genusCharacter (-7) (-43) b :=
  genusCharacter_mul _ _ ha hb

/-- Complete multiplicativity with multiplicity: `ε_{−7,−43}(25) = ε(5)² = 1` and
`ε_{−7,−43}(75) = ε(3) ε(5)² = −1`.
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_twentyfive_seventyfive :
    genusCharacter (-7) (-43) 25 = 1 ∧ genusCharacter (-7) (-43) 75 = -1 := by
  have h25 : genusCharacter (-7) (-43) 25 = 1 := by
    rw [show (25 : ℕ) = 5 * 5 from rfl, gc_prod 5 5, gc_five]; norm_num
  refine ⟨h25, ?_⟩
  rw [show (75 : ℕ) = 3 * 25 from rfl, gc_prod 3 25, gc_three, h25]; norm_num

/-- At `p = 2` the Kronecker symbol is used: `ε_{−3,−4}(2) = (−3/2) = −1`
(`−3 ≡ 5 mod 8`), while the Jacobi symbol would give `1`.
Catalogue: nt-def-genus-character. -/
theorem genusCharacter_two : genusCharacter (-3) (-4) 2 = -1 := by
  simp only [genusCharacter, Nat.primeFactorsList_prime Nat.prime_two, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, if_true, ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

/-- Test (source's table for `D₁ = −7`, `D₂ = −43`): `F(3) = 3` and `F(73) = 73`.
Catalogue: nt-def-the-arithmetic-function-f-n. -/
theorem grossZagierF_three_seventythree :
    grossZagierF (-7) (-43) 3 = 3 ∧ grossZagierF (-7) (-43) 73 = 73 := by
  norm_num [grossZagierF, genusCharacter, Nat.divisors_ofNat]

/-- `F(75) = 3` (`75 = 3·5²`, `ε(3) = ε(5) = −1`).
Catalogue: nt-def-the-arithmetic-function-f-n. -/
theorem grossZagierF_seventyfive : grossZagierF (-7) (-43) 75 = 3 := by
  have hd : Nat.divisors 75 = {1, 3, 5, 15, 25, 75} := by decide
  obtain ⟨h25, h75⟩ := genusCharacter_twentyfive_seventyfive
  have h15 : genusCharacter (-7) (-43) 15 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 from rfl, gc_prod 3 5, gc_three, gc_five]; norm_num
  rw [grossZagierF, hd]
  norm_num [Finset.prod_insert, gc_one, gc_three, gc_five, h15, h25, h75]

/-- `F(63) = 7` (`63 = 3²·7`, `7 ∣ D₁`, `ε(7) = χ_{−43}(7) = −1`).
Catalogue: nt-def-the-arithmetic-function-f-n. -/
theorem grossZagierF_sixtythree : grossZagierF (-7) (-43) 63 = 7 := by
  have hd : Nat.divisors 63 = {1, 3, 7, 9, 21, 63} := by decide
  have h9 : genusCharacter (-7) (-43) 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl, gc_prod 3 3, gc_three]; norm_num
  have h21 : genusCharacter (-7) (-43) 21 = 1 := by
    rw [show (21 : ℕ) = 3 * 7 from rfl, gc_prod 3 7, gc_three, genusCharacter_seven]; norm_num
  have h63 : genusCharacter (-7) (-43) 63 = -1 := by
    rw [show (63 : ℕ) = 9 * 7 from rfl, gc_prod 9 7, h9, genusCharacter_seven]; norm_num
  rw [grossZagierF, hd]
  norm_num [Finset.prod_insert, gc_one, gc_three, genusCharacter_seven, h9, h21, h63]

/-- Degenerate: `F(0) = F(1) = 1` for all `D₁`, `D₂` (`n = 0` has no divisors in `ℕ`'s
convention; `1 = 1^{ε(1)}`).
Catalogue: nt-def-the-arithmetic-function-f-n. -/
theorem grossZagierF_zero_one (D₁ D₂ : ℤ) :
    grossZagierF D₁ D₂ 0 = 1 ∧ grossZagierF D₁ D₂ 1 = 1 := by
  simp [grossZagierF]

/-- Test (the rest of the source's table for `D₁ = −7`, `D₂ = −43`): `F(69) = 3²`,
`F(55) = 5²`, `F(45) = 5`, `F(33) = 3²` and `F(19) = 19`.
Catalogue: nt-def-the-arithmetic-function-f-n. -/
theorem grossZagierF_sixtynine_fiftyfive_fortyfive_thirtythree_nineteen :
    grossZagierF (-7) (-43) 69 = 9 ∧ grossZagierF (-7) (-43) 55 = 25 ∧
      grossZagierF (-7) (-43) 45 = 5 ∧ grossZagierF (-7) (-43) 33 = 9 ∧
      grossZagierF (-7) (-43) 19 = 19 := by
  have h11 : genusCharacter (-7) (-43) 11 = 1 := by
    rw [genusCharacter_prime _ _ (by norm_num) (by norm_num)]; norm_num
  have h19 : genusCharacter (-7) (-43) 19 = -1 := by
    rw [genusCharacter_prime _ _ (by norm_num) (by norm_num)]; norm_num
  have h23 : genusCharacter (-7) (-43) 23 = 1 := by
    rw [genusCharacter_prime _ _ (by norm_num) (by norm_num)]; norm_num
  have h9 : genusCharacter (-7) (-43) 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl, gc_prod 3 3, gc_three]; norm_num
  have h15 : genusCharacter (-7) (-43) 15 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 from rfl, gc_prod 3 5, gc_three, gc_five]; norm_num
  have h33 : genusCharacter (-7) (-43) 33 = -1 := by
    rw [show (33 : ℕ) = 3 * 11 from rfl, gc_prod 3 11, gc_three, h11]; norm_num
  have h45 : genusCharacter (-7) (-43) 45 = -1 := by
    rw [show (45 : ℕ) = 9 * 5 from rfl, gc_prod 9 5, h9, gc_five]; norm_num
  have h55 : genusCharacter (-7) (-43) 55 = -1 := by
    rw [show (55 : ℕ) = 5 * 11 from rfl, gc_prod 5 11, gc_five, h11]; norm_num
  have h69 : genusCharacter (-7) (-43) 69 = -1 := by
    rw [show (69 : ℕ) = 3 * 23 from rfl, gc_prod 3 23, gc_three, h23]; norm_num
  have d69 : Nat.divisors 69 = {1, 3, 23, 69} := by decide
  have d55 : Nat.divisors 55 = {1, 5, 11, 55} := by decide
  have d45 : Nat.divisors 45 = {1, 3, 5, 9, 15, 45} := by decide
  have d33 : Nat.divisors 33 = {1, 3, 11, 33} := by decide
  have d19 : Nat.divisors 19 = {1, 19} := by decide
  simp only [grossZagierF, d69, d55, d45, d33, d19]
  norm_num [Finset.prod_insert, gc_one, gc_three, gc_five, h9, h11, h15, h19, h23, h33, h45, h55,
    h69]

/-- `k ↦ k(k + 1)/2` is monotone on `ℕ`. -/
lemma tri_mono {c k : ℕ} (h : c ≤ k) : c * (c + 1) / 2 ≤ k * (k + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- `Δ_1(3) = 1` (`3` is triangular, and counted once, not once per `a` and `1 − a`).
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
theorem sumTriangularCount_one_three : Nat.sumTriangularCount 1 3 = 1 := by
  rw [Nat.sumTriangularCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ => 2, by decide⟩, fun ⟨k, hk⟩ => ?_⟩
  simp only [Fin.sum_univ_one] at hk
  have h0 : k 0 = 2 := by
    have hle : k 0 ≤ 2 := by
      by_contra h
      have := tri_mono (c := 3) (k := k 0) (by omega)
      norm_num at this
      omega
    interval_cases h : k 0 <;> omega
  exact Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)

/-- `Δ_1(2) = 0` (`2` is not triangular).
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
theorem sumTriangularCount_one_two : Nat.sumTriangularCount 1 2 = 0 := by
  rw [Nat.sumTriangularCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨k, hk⟩ => ?_⟩
  simp only [Fin.sum_univ_one] at hk
  have hle : k 0 ≤ 1 := by
    by_contra h
    have := tri_mono (c := 2) (k := k 0) (by omega)
    norm_num at this
    omega
  interval_cases h : k 0 <;> omega

/-- Characterisation: sums are ordered: `Δ_2(1) = 2` (`1 = 0 + 1 = 1 + 0`).
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
theorem sumTriangularCount_two_one : Nat.sumTriangularCount 2 1 = 2 := by
  have hS : {k : Fin 2 → ℕ | ∑ i, k i * (k i + 1) / 2 = 1} = {![0, 1], ![1, 0]} := by
    ext k
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : k 0 ≤ 1 := by
        by_contra hc
        have := tri_mono (c := 2) (k := k 0) (by omega)
        norm_num at this
        omega
      have h1 : k 1 ≤ 1 := by
        by_contra hc
        have := tri_mono (c := 2) (k := k 1) (by omega)
        norm_num at this
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with ha | ha <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with hb | hb <;>
        rw [ha, hb] at h
      · omega
      · exact Or.inl (funext (Fin.forall_fin_two.2 ⟨by simp [ha], by simp [hb]⟩))
      · exact Or.inr (funext (Fin.forall_fin_two.2 ⟨by simp [ha], by simp [hb]⟩))
      · omega
    · rintro (rfl | rfl) <;> simp
  show Nat.card ({k : Fin 2 → ℕ | ∑ i, k i * (k i + 1) / 2 = 1} : Set (Fin 2 → ℕ)) = 2
  rw [hS, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  simpa using congr_fun h 0

/-- Degenerate: `Δ_m(0) = 1` (only the zero tuple) for every `m`.
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
theorem sumTriangularCount_zero_right (m : ℕ) : Nat.sumTriangularCount m 0 = 1 := by
  rw [Nat.sumTriangularCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun ⟨k, hk⟩ => Subtype.ext (funext fun i => ?_)⟩
  have hi := (Finset.sum_eq_zero_iff.1 hk) i (Finset.mem_univ i)
  by_contra hne
  have := tri_mono (c := 1) (k := k i) (by simp at hne ⊢; omega)
  norm_num at this
  omega

/-- Degenerate: `Δ_0(n) = 1` for `n = 0` and `0` otherwise (the empty sum).
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
theorem sumTriangularCount_zero_left (n : ℕ) :
    Nat.sumTriangularCount 0 n = if n = 0 then 1 else 0 := by
  rw [Nat.sumTriangularCount]
  split_ifs with hn
  · subst hn
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, by simp⟩, fun ⟨k, _⟩ => Subtype.ext (Subsingleton.elim _ _)⟩
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨k, hk⟩ => hn (by simpa using hk.symm)⟩

/-- Degenerate: `P_0 = 1` (empty products), matching `Δ_0(0) = 1`.
Catalogue: nt-def-kac-wakimoto-polynomial-p-s. -/
theorem kacWakimotoPoly_zero : kacWakimotoPoly 0 = 1 := by
  simp [kacWakimotoPoly]

/-- Characterisation: `P_1(a) = a`, so the formula for `s = 1` is Legendre's
`Δ_4(n) = σ(2n + 1)`.
Catalogue: nt-def-kac-wakimoto-polynomial-p-s. -/
theorem kacWakimotoPoly_one : kacWakimotoPoly 1 = X 0 := by
  simp [kacWakimotoPoly, Finset.prod_filter]

/-- `P_2(1, 3) = 3·8²/384 = 1/2`; with `P_2(3, 1) = 1/2` and `P_2(1, 1) = 0` this gives
`Δ_16(0) = 1` (`r₁a₁ + r₂a₂ = 4`).
Catalogue: nt-def-kac-wakimoto-polynomial-p-s. -/
theorem kacWakimotoPoly_two_eval : eval ![1, 3] (kacWakimotoPoly 2) = 1 / 2 := by
  have hprod : ∏ j ∈ Finset.Icc 1 3, j.factorial = 12 := by decide
  norm_num [kacWakimotoPoly, Finset.prod_filter, Fin.prod_univ_two, hprod]

/-- Degenerate: `f_D` does not exist for `D ≡ 2 (mod 4)` (outside the plus space), so
`A_{−2} = 0`.
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem zagierFormCoeff_neg_two : zagierFormCoeff (-2) = 0 := by
  rw [zagierFormCoeff, dif_neg]
  rintro ⟨a, ha1, -, hplus, -⟩
  have := hplus (-2) (by rw [ha1]; exact one_ne_zero)
  omega

/-- Characterisation: the expansion begins with `q^D`: `A_D(D) = 1` whenever `f_D` exists.
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem zagierFormCoeff_self {D : ℤ} (h : ∃ a, IsZagierFormCoeffs D a) :
    zagierFormCoeff D D = 1 := by
  rw [zagierFormCoeff, dif_pos h]
  exact h.choose_spec.1

/-- Characterisation: `f_D = q^D + O(q)`: `A_D(m) = 0` for `m ≤ 0`, `m ≠ D` (no constant term).
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem zagierFormCoeff_eq_zero_of_nonpos {D m : ℤ} (hm : m ≤ 0) (hmD : m ≠ D) :
    zagierFormCoeff D m = 0 := by
  unfold zagierFormCoeff
  split_ifs with h
  · exact h.choose_spec.2.1 m hm hmD
  · rfl

/-- Computation: the coefficient sequence supported at `1` has `q`-series `q = e^{2πiz}` (the
normalisation `q = e^{2πiz}`, not Mathlib's `e^{πiz}`).
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem laurentQSeries_single_one (z : ℍ) :
    laurentQSeries (fun m => if m = 1 then 1 else 0) z = cexp (2 * π * I * z) := by
  rw [laurentQSeries, tsum_eq_single 1 (fun m hm => by simp [hm])]
  simp

/-- Non-instance: no sequence satisfies `IsZagierFormCoeffs (−1)`, since `−1 ≡ 3 (mod 4)` lies
outside Kohnen's plus space.
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem not_isZagierFormCoeffs_neg_one (a : ℤ → ℂ) : ¬ IsZagierFormCoeffs (-1) a := by
  rintro ⟨ha1, -, hplus, -⟩
  have := hplus (-1) (by rw [ha1]; exact one_ne_zero)
  omega

/-- `(n + 1)²` is positive. -/
lemma sq_succ_pos (n : ℕ) : (0 : ℤ) < ((n : ℤ) + 1) ^ 2 := by positivity

open Classical in
/-- The coefficients of `θ = 1 + 2q + 2q⁴ + 2q⁹ + ⋯`: `1` at `0`, `2` at each positive square,
`0` elsewhere. -/
def thetaCoeff (m : ℤ) : ℂ :=
  if m = 0 then 1 else if ∃ n : ℕ, ((n : ℤ) + 1) ^ 2 = m then 2 else 0

/-- `θ(z) = jacobiTheta (2z)`. -/
lemma theta_eq_jacobiTheta (z : ℍ) : theta z = jacobiTheta (2 * z) := by
  unfold theta jacobiTheta
  congr 1; ext n; congr 1; ring

open Classical in
/-- The `q`-series of `thetaCoeff` converges to `θ` at every `z ∈ ℍ`. -/
lemma hasSum_thetaCoeff (z : ℍ) :
    HasSum (fun m : ℤ => thetaCoeff m * cexp (2 * π * I * m * z)) (theta z) := by
  have hτ : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  have h0 : HasSum (fun m : ℤ => if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) ^ 2 := by
    intro n k h
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h
    omega
  have h1 : HasSum (fun m : ℤ => if ∃ n : ℕ, ((n : ℤ) + 1) ^ 2 = m then
      2 * cexp (2 * π * I * m * z) else 0) (2 * ((jacobiTheta (2 * z) - 1) / 2)) := by
    rw [← hinj.hasSum_iff]
    · refine ((hasSum_nat_jacobiTheta hτ).mul_left 2).congr_fun fun n => ?_
      rw [Function.comp_apply, if_pos ⟨n, rfl⟩]
      congr 2; push_cast; ring
    · intro m hm
      rw [if_neg (by rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩)]
  convert h0.add h1 using 1
  · ext m
    unfold thetaCoeff
    by_cases hm : m = 0
    · subst hm
      simp only [if_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [if_neg fun ⟨n, hn⟩ => (sq_succ_pos n).ne' hn, add_zero]
    · simp only [hm, if_false, zero_add]
      split_ifs <;> simp
  · rw [theta_eq_jacobiTheta]; ring

/-- `f_0 = θ` as `q`-series: `Σ thetaCoeff(m) qᵐ = θ`. -/
lemma laurentQSeries_thetaCoeff : laurentQSeries thetaCoeff = theta :=
  funext fun z => (hasSum_thetaCoeff z).tsum_eq

/-- Growth bound `‖θ(z)‖ ≤ 1 + 1/Im z ≤ e^{Im z + 1/Im z}`, from Mathlib's bound for
`‖jacobiTheta τ − 1‖`. -/
lemma norm_theta_le (z : ℍ) : ‖theta z‖ ≤ 1 * Real.exp (1 * (z.im + z.im⁻¹)) := by
  have hy := z.im_pos
  have hτ : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  have hb := norm_jacobiTheta_sub_one_le hτ
  have him : (2 * (z : ℂ)).im = 2 * z.im := by simp
  rw [him] at hb
  set t := Real.exp (-π * (2 * z.im)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hte : t * Real.exp (2 * π * z.im) = 1 := by
    rw [ht, ← Real.exp_add]; ring_nf; simp
  have hexp := Real.add_one_le_exp (2 * π * z.im)
  have htl : t * (1 + 2 * π * z.im) ≤ 1 := by
    calc t * (1 + 2 * π * z.im) ≤ t * Real.exp (2 * π * z.im) := by gcongr; linarith
      _ = 1 := hte
  have ht1 : t < 1 := by nlinarith [mul_pos (mul_pos ht0 Real.pi_pos) hy]
  have hkey : 2 / (1 - t) * t ≤ z.im⁻¹ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ hy]
    nlinarith [Real.pi_gt_three, mul_pos ht0 hy]
  have h1 : ‖theta z‖ ≤ 1 + z.im⁻¹ := by
    have := norm_sub_norm_le (theta z) 1
    rw [theta_eq_jacobiTheta] at this ⊢
    simp only [norm_one] at this
    linarith
  have h2 := Real.add_one_le_exp z.im⁻¹
  have h3 : Real.exp z.im⁻¹ ≤ Real.exp (z.im + z.im⁻¹) := Real.exp_le_exp.2 (by linarith)
  simp only [one_mul]
  linarith

open Classical in
/-- Characterisation (`f_0 = θ`, non-vacuity): `θ`'s coefficient sequence (`1` at `0`, `2` at the
positive squares, `0` elsewhere) satisfies `IsZagierFormCoeffs 0`, so the predicate is inhabited.
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
theorem isZagierFormCoeffs_zero_theta : IsZagierFormCoeffs 0 thetaCoeff := by
  refine ⟨by simp [thetaCoeff], fun m hm hm0 => ?_, fun m hm => ?_,
    fun z => (hasSum_thetaCoeff z).summable, fun γ _ z => ?_, 1, 1, fun z => ?_⟩
  · have : ¬ ∃ n : ℕ, ((n : ℤ) + 1) ^ 2 = m := fun ⟨n, hn⟩ => by
      have := sq_succ_pos n
      omega
    simp [thetaCoeff, hm0, this]
  · unfold thetaCoeff at hm
    split_ifs at hm with h0 h1
    · omega
    · obtain ⟨n, rfl⟩ := h1
      rw [sq, Int.mul_emod]
      have : ((n : ℤ) + 1) % 4 = 0 ∨ ((n : ℤ) + 1) % 4 = 1 ∨ ((n : ℤ) + 1) % 4 = 2 ∨
          ((n : ℤ) + 1) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> norm_num
    · exact absurd rfl hm
  · rw [laurentQSeries_thetaCoeff, mul_comm]
  · rw [laurentQSeries_thetaCoeff]; exact norm_theta_le z

end RepresentationSanity

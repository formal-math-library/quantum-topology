import Canon.NumberTheory.PrimitiveRoot.Algorithm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Simproc.Factors

namespace PrimitiveRootAlgorithmSanity

open EuclideanDomain Polynomial ZMod Computability

/-- One row of the trace when the next remainder is non-zero. -/
private theorem xgcdTraceAux_step {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {r s t r' s' t' : R} (h : r' ≠ 0) :
    xgcdTraceAux r s t r' s' t' =
      (r, s, t) :: xgcdTraceAux r' s' t' (r % r') (s - r / r' * s') (t - r / r' * t') := by
  rw [xgcdTraceAux, dif_neg h]

/-- The last two rows. -/
private theorem xgcdTraceAux_zero {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {r s t r' s' t' : R} (h : r' = 0) :
    xgcdTraceAux r s t r' s' t' = [(r, s, t), (r', s', t')] := by
  rw [xgcdTraceAux, dif_pos h]

/-- `EEA(100, 35)`: remainders `100, 35, 30, 5, 0`, `s = 1, 0, 1, −1, 7`, `t = 0, 1, −2, 3, −20`. -/
theorem xgcdTrace_hundred_thirtyFive :
    xgcdTrace (100 : ℤ) 35 = [(100, 1, 0), (35, 0, 1), (30, 1, -2), (5, -1, 3), (0, 7, -20)] := by
  unfold xgcdTrace
  simp (disch := decide) only [xgcdTraceAux_step, xgcdTraceAux_zero]
  decide

/-- Degenerate case `h = 0` (`λ = 0`): `EEA(g, 0) = ((g, 1, 0), (0, 0, 1))`. -/
theorem xgcdTrace_zero_right {R : Type*} [EuclideanDomain R] [DecidableEq R] (g : R) :
    xgcdTrace g 0 = [(g, 1, 0), (0, 0, 1)] := by
  unfold xgcdTrace
  rw [xgcdTraceAux, dif_pos rfl]

/-- Over a field `F`, `EEA(X², X) = ((X², 1, 0), (X, 0, 1), (0, 1, −X))`. -/
theorem xgcdTrace_X_sq_X {F : Type*} [Field F] [DecidableEq F[X]] :
    xgcdTrace (X ^ 2 : F[X]) X = [(X ^ 2, 1, 0), (X, 0, 1), (0, 1, -X)] := by
  have hdiv : (X ^ 2 : F[X]) / X = X := by
    rw [pow_two, EuclideanDomain.mul_div_assoc X (dvd_refl X), EuclideanDomain.div_self X_ne_zero,
      mul_one]
  have hmod : (X ^ 2 : F[X]) % X = 0 := EuclideanDomain.mod_eq_zero.2 (dvd_pow_self X two_ne_zero)
  have key : ∀ a b : F[X], a = 0 → b = X →
      [(X ^ 2, 1, 0), (X, 0, 1), (a, 1 - b * 0, 0 - b * 1)] =
        [((X : F[X]) ^ 2, (1 : F[X]), (0 : F[X])), (X, 0, 1), (0, 1, -X)] := by
    rintro a b rfl rfl; simp only [mul_zero, sub_zero, mul_one, zero_sub]
  unfold xgcdTrace
  rw [xgcdTraceAux_step X_ne_zero, xgcdTraceAux_zero hmod]
  exact key _ _ hmod hdiv

/-- `[1] ∈ (ℤ_n^*)^m` for every `n` and every integer `m`. -/
theorem one_mem_range_zpowGroupHom_units (n : ℕ) (m : ℤ) :
    (1 : (ZMod n)ˣ) ∈ ((zpowGroupHom m : (ZMod n)ˣ →* (ZMod n)ˣ).range : Set (ZMod n)ˣ) :=
  ⟨1, one_zpow m⟩

/-- Degenerate case `m = 0`: `(ℤ_n^*)^0 = {[1]}`. -/
theorem range_zpowGroupHom_zero_units (n : ℕ) :
    ((zpowGroupHom 0 : (ZMod n)ˣ →* (ZMod n)ˣ).range : Set (ZMod n)ˣ) = {1} :=
  Set.ext fun _ => ⟨fun ⟨γ, h⟩ => h ▸ zpow_zero γ, fun h => ⟨1, (zpow_zero 1).trans h.symm⟩⟩

/-- The unit `[3]` of `ℤ_7` (inverse `[5]`). -/
private def threeUnit : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- `[2] = [3]² ∈ (ℤ_7^*)^2` (a square that is not a square root of `1`). -/
theorem two_mem_range_zpowGroupHom_seven :
    ∃ β ∈ ((zpowGroupHom 2 : (ZMod 7)ˣ →* (ZMod 7)ˣ).range : Set (ZMod 7)ˣ), (β : ZMod 7) = 2 :=
  ⟨threeUnit ^ (2 : ℤ), ⟨_, rfl⟩, by rw [zpow_two]; decide⟩

/-- `[3] ∉ (ℤ_7^*)^2`: not every unit is a square. -/
theorem three_not_mem_range_zpowGroupHom_seven :
    ∀ β ∈ ((zpowGroupHom 2 : (ZMod 7)ˣ →* (ZMod 7)ˣ).range : Set (ZMod 7)ˣ), (β : ZMod 7) ≠ 3 := by
  rintro _ ⟨β, rfl⟩
  simp only [zpowGroupHom_apply, zpow_two, Units.val_mul]
  generalize (β : ZMod 7) = x
  revert x
  decide

/-- `3` is a Sophie Germain prime (`7` is prime). -/
theorem isSophieGermainPrime_three : Nat.IsSophieGermainPrime 3 := by
  norm_num [Nat.IsSophieGermainPrime]

/-- `2` is a Sophie Germain prime (`5` is prime). -/
theorem isSophieGermainPrime_two : Nat.IsSophieGermainPrime 2 := by
  norm_num [Nat.IsSophieGermainPrime]

/-- `7` is not a Sophie Germain prime (`15` is composite), although `2 · 7 − 1` and `(7 − 1)/2`
are prime. -/
theorem not_isSophieGermainPrime_seven : ¬ Nat.IsSophieGermainPrime 7 := by
  norm_num [Nat.IsSophieGermainPrime]

/-- Degenerate case of step (1): the smallest primitive root modulo `2` is `1`. -/
theorem smallestPrimitiveRoot_two : smallestPrimitiveRoot 2 = 1 := by decide

/-- The prime divisors of `40`. -/
private theorem primeFactors_forty : Nat.primeFactors (41 - 1) = {2, 5} := by
  simp only [Nat.reduceSub, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

/-- The smallest primitive root modulo `41` is `6` (`2, 4, 5` are squares, `3` has order `8`). -/
theorem smallestPrimitiveRoot_fortyOne : smallestPrimitiveRoot 41 = 6 := by
  rw [smallestPrimitiveRoot, if_neg (by decide), primeFactors_forty]
  decide +kernel

/-- `2` has order `3` modulo `7`. -/
private theorem orderOf_two_seven : orderOf (2 : ZMod 7) = 3 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- `2` has order `10` modulo `11`. -/
private theorem orderOf_two_eleven : orderOf (2 : ZMod 11) = 10 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- Modulo the safe prime `11`, `2` has order `10` and is the output. -/
theorem safePrimeGenerator_eleven : safePrimeGenerator 11 = 2 := by
  rw [safePrimeGenerator, if_pos (orderOf_two_eleven.trans (by norm_num))]

/-- Modulo the safe prime `7`, `2` has order `3` and the output is `-2 = 5`. -/
theorem safePrimeGenerator_seven : safePrimeGenerator 7 = 5 := by
  rw [safePrimeGenerator, if_neg (by rw [orderOf_two_seven]; decide)]
  decide

/-- `2` has order `4` modulo `5`. -/
private theorem orderOf_two_five : orderOf (2 : ZMod 5) = 4 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- Boundary case, the smallest safe prime `5` (`q = (5 − 1)/2 = 2`, so the orders `2` and `q`
coincide): `2` has order `4` and is the output. -/
theorem safePrimeGenerator_five : safePrimeGenerator 5 = 2 := by
  rw [safePrimeGenerator, if_pos (orderOf_two_five.trans (by norm_num))]

/-- The output modulo `7` generates `(ℤ/7ℤ)^*`: it has order `6`. -/
theorem orderOf_safePrimeGenerator_seven : orderOf (safePrimeGenerator 7) = 6 := by
  rw [safePrimeGenerator_seven]
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- The unit `[2]` of `ℤ_13` (inverse `[7]`). -/
private def twoUnit : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

/-- Modulo `13` (`12 = 2² · 3`) with choices `1, 2, 2`: `1` is rejected for `q = 2`, then
`γ_1 = 2³ = 8`, `γ_2 = 2⁴ = 3`, output `8 · 3 = 11`. -/
theorem randomGeneratorRun_thirteen :
    (randomGeneratorRun 13 [(2, 2), (3, 1)] [1, twoUnit, twoUnit]).map Units.val = some 11 := by
  decide +kernel

/-- Each prime factor consumes its own choice: one choice for two factors gives no output. -/
theorem randomGeneratorRun_thirteen_exhausted :
    randomGeneratorRun 13 [(2, 2), (3, 1)] [twoUnit] = none := by
  decide +kernel

/-- Degenerate case `p = 2`: `p − 1 = 1` has no prime factor and the output is `[1]`. -/
theorem randomGeneratorRun_two : randomGeneratorRun 2 [] [] = some 1 := rfl

/-- Modulo `5`, the path drawing `γ = 2` (bits `010`) halts with `β = 2`, and `2² = −1`. -/
theorem sqrtNegOneTrial_five :
    ((sqrtNegOneTrial 5).run [false, true, false]).map Prod.snd = some 2 := by
  decide +kernel

/-- Modulo `5`, the path drawing `γ = 1` (bits `001`) is rejected (`1² ≠ −1`) and does not halt. -/
theorem sqrtNegOneTrial_five_reject :
    (sqrtNegOneTrial 5).run [false, false, true] = none := by
  decide +kernel

/-- Every output of `firstSplit r σ` is a value of `r`. -/
private theorem firstSplit_prop {γ : Type} (P : γ → Prop) :
    ∀ (σ : List Bool) (r : List Bool → Option γ), (∀ ω g, r ω = some g → P g) →
      ∀ g rest, ProbabilisticExecution.firstSplit r σ = some (g, rest) → P g := by
  intro σ
  induction σ with
  | nil =>
    intro r hr g rest h
    obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact hr _ _ hg'
  | cons b σ ih =>
    intro r hr g rest h
    simp only [ProbabilisticExecution.firstSplit] at h
    split at h
    · next g' hg' => cases h; exact hr _ _ hg'
    · exact ih _ (fun ω g hg => hr _ g hg) g rest h

/-- A rejection loop whose test rejects every output of `A` never halts. -/
private theorem rejectionLoop_none_of_reject {α : Type} (A : ProbabilisticExecution α)
    (B : α → ProbabilisticExecution Bool)
    (hA : ∀ ω t y, A.run ω = some (t, y) → ∀ ω' t' b, (B y).run ω' = some (t', b) → b = false) :
    ∀ n σ, ProbabilisticExecution.rejectionLoop A B n σ = none := by
  intro n
  induction n with
  | zero => intro σ; rfl
  | succ n ih =>
    intro σ
    simp only [ProbabilisticExecution.rejectionLoop]
    cases ha : ProbabilisticExecution.firstSplit A.run σ with
    | none => rfl
    | some a =>
      have hQ := firstSplit_prop
        (fun x : ℕ × α => ∀ ω' t' b, (B x.2).run ω' = some (t', b) → b = false) σ A.run
        (fun ω x hx => hA ω x.1 x.2 hx) a.1 a.2 ha
      simp only [Option.bind_some]
      cases hb : ProbabilisticExecution.firstSplit (B a.1.2).run a.2 with
      | none => rfl
      | some b =>
        have hf : b.1.2 = false := firstSplit_prop (fun x : ℕ × Bool => x.2 = false) a.2
          (B a.1.2).run (fun ω x hx => hQ ω x.1 x.2 hx) b.1 b.2 hb
        simp only [Option.bind_some, hf, cond_false, ih, Option.map_none]

/-- Degenerate case `p = 3 ≡ 3 (mod 4)`: `β = γ^0 = 1` and `1² ≠ −1`, so no path halts. -/
theorem sqrtNegOneTrial_three (ω : List Bool) : (sqrtNegOneTrial 3).run ω = none := by
  refine rejectionLoop_none_of_reject _ _ ?_ _ ω
  intro ω t y h ω' t' b hb
  obtain ⟨⟨t₀, γ⟩, -, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  simp only [ProbabilisticExecution.deterministic] at hb
  split at hb
  · cases hb
    simp only [Nat.reduceSub, Nat.reduceDiv, pow_zero, one_pow]
    decide
  · cases hb

/-- `⌊√1009⌋ = 31`. -/
private theorem sqrt_1009 : Nat.sqrt 1009 = 31 := by
  have h : 31 = Nat.sqrt 1009 := Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩
  exact h.symm

/-- `⌊√5⌋ = 2`. -/
private theorem sqrt_5 : Nat.sqrt 5 = 2 := by
  have h : 2 = Nat.sqrt 5 := Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩
  exact h.symm

/-- On `p = 1009` with `β = [540]` (`540² ≡ −1`) the output is `(28, 15)`, and
`28² + 15² = 1009`. -/
theorem twoSquaresOfSqrtNegOne_1009 : twoSquaresOfSqrtNegOne 1009 540 = some (28, 15) := by
  unfold twoSquaresOfSqrtNegOne xgcdTrace
  rw [sqrt_1009]
  simp (disch := decide +kernel) only [xgcdTraceAux_step, xgcdTraceAux_zero]
  decide +kernel

/-- On `p = 5` with `β = [2]`: `EEA(5, 2)` has rows `(5,1,0), (2,0,1), (1,1,−2), (0,−2,5)`, and the
first remainder below `⌊√5⌋ + 1 = 3` gives `(2, 1)`. -/
theorem twoSquaresOfSqrtNegOne_five : twoSquaresOfSqrtNegOne 5 2 = some (2, 1) := by
  unfold twoSquaresOfSqrtNegOne xgcdTrace
  rw [sqrt_5]
  simp (disch := decide +kernel) only [xgcdTraceAux_step, xgcdTraceAux_zero]
  decide +kernel

/-- Modulo `5`, the path drawing `γ = 2` outputs `(r, t) = (2, 1)`, and `5 = 2² + 1²`. -/
theorem twoSquaresDecomposition_five :
    ((twoSquaresDecomposition 5).run [false, true, false]).map Prod.snd = some (some (2, 1)) := by
  obtain ⟨⟨t, β⟩, hr, hβ⟩ := Option.map_eq_some_iff.mp sqrtNegOneTrial_five
  simp only at hβ
  subst hβ
  simp only [twoSquaresDecomposition, ProbabilisticExecution.map, hr, Option.map_some,
    twoSquaresOfSqrtNegOne_five]

end PrimitiveRootAlgorithmSanity

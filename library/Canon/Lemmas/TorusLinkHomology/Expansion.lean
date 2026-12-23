/-
Lemmas on the expansion of rational functions in `q`, `t`, `a` in the grading variables
`Q`, `A`, `T`.
-/
import Canon.TorusLinkHomology.Expansion
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.RingTheory.HahnSeriesGeometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Lemmas on the expansion in the grading variables

The coefficients `HogancampMellit.expansionCoeff` of the expansion of an element of `ℚ(q, t, a)`
in the variables `Q`, `A`, `T`: the values on the variables, the effect of multiplying by a
monomial, the geometric series `(1 - q)⁻¹` and its powers, and the fact that on the semiring
`ℕ[q, t^{±1}, a, (1 - q)⁻¹]` all coefficients are natural numbers, supported on even powers of
`Q` and `T` and nonnegative powers of `A`.  Two graded ranks are expanded: that of the unlink,
`((1 + a) / (1 - q)) ^ n`, in closed form, and some coefficients of that of the torus link
`T(4, 6)`.
-/

noncomputable section

namespace HogancampMellit

open MvPolynomial

/-- On polynomials the expansion is the substitution. -/
theorem expansion_algebraMap (p : MvPolynomial (Fin 3) ℚ) :
    expansion (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) p) =
      substQAT p :=
  IsFractionRing.lift_algebraMap _ _

/-- The substitution sends a variable to the monomial with its exponents. -/
theorem substQAT_X (i : Fin 3) : substQAT (X i) = HahnSeries.single (varExponent i) 1 := by
  simp [substQAT]

/-- The expansion of `q` is `Q²`. -/
theorem expansion_q : expansion q = HahnSeries.single (toLex (2, toLex (0, 0))) 1 := by
  rw [q, expansion_algebraMap, substQAT_X]
  rfl

/-- The expansion of `t` is `Q⁻² T²`. -/
theorem expansion_t : expansion t = HahnSeries.single (toLex (-2, toLex (0, 2))) 1 := by
  rw [t, expansion_algebraMap, substQAT_X]
  rfl

/-- The expansion of `a` is `Q⁻² A`. -/
theorem expansion_a : expansion a = HahnSeries.single (toLex (-2, toLex (1, 0))) 1 := by
  rw [a, expansion_algebraMap, substQAT_X]
  rfl

/-- The expansion of `t⁻¹` is `Q² T⁻²`. -/
theorem expansion_inv_t : expansion t⁻¹ = HahnSeries.single (toLex (2, toLex (0, -2))) 1 := by
  rw [map_inv₀, expansion_t, HahnSeries.inv_single, inv_one]
  rfl

/-- The expansion is injective: a rational function is determined by its series. -/
theorem expansion_injective : Function.Injective expansion :=
  expansion.injective

/-- A rational function is determined by the coefficients of its expansion. -/
theorem expansionCoeff_ext {x y : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (h : ∀ i j k, expansionCoeff x i j k = expansionCoeff y i j k) : x = y := by
  apply expansion_injective
  ext g
  exact h (ofLex g).1 (ofLex (ofLex g).2).1 (ofLex (ofLex g).2).2

/-- The expansion of `0` has no nonzero coefficient. -/
theorem expansionCoeff_zero (i j k : ℤ) : expansionCoeff 0 i j k = 0 := by
  simp [expansionCoeff]

/-- The coefficients of the expansion are additive. -/
theorem expansionCoeff_add (x y : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (x + y) i j k = expansionCoeff x i j k + expansionCoeff y i j k := by
  simp [expansionCoeff]

/-- The coefficients of the expansion change sign with the rational function. -/
theorem expansionCoeff_neg (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (-x) i j k = -expansionCoeff x i j k := by
  simp [expansionCoeff]

/-- The expansion is the only homomorphism from `ℚ(q, t, a)` to the Hahn series that sends
`q`, `t`, `a` to `Q²`, `Q⁻² T²`, `Q⁻² A`. -/
theorem eq_expansion_of_apply
    (φ : FractionRing (MvPolynomial (Fin 3) ℚ) →+* HahnSeries (ℤ ×ₗ ℤ ×ₗ ℤ) ℚ)
    (hq : φ q = HahnSeries.single (toLex (2, toLex (0, 0))) 1)
    (ht : φ t = HahnSeries.single (toLex (-2, toLex (0, 2))) 1)
    (ha : φ a = HahnSeries.single (toLex (-2, toLex (1, 0))) 1) : φ = expansion := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 3) ℚ))
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · intro i
    fin_cases i
    · exact hq.trans expansion_q.symm
    · exact ht.trans expansion_t.symm
    · exact ha.trans expansion_a.symm

/-- The expansion of `1` is the constant series `1`. -/
theorem expansionCoeff_one (i j k : ℤ) :
    expansionCoeff 1 i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  have hiff : (toLex (i, toLex (j, k)) : ℤ ×ₗ ℤ ×ₗ ℤ) = 0 ↔ i = 0 ∧ j = 0 ∧ k = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun x => (ofLex x).1) h
      have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) h
      have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) h
      exact ⟨h1, h2, h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  rw [expansionCoeff, map_one, HahnSeries.coeff_one]
  by_cases h : i = 0 ∧ j = 0 ∧ k = 0
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.mp h')]

/-- Multiplying by `q` shifts the exponent of `Q` by two. -/
theorem expansionCoeff_q_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (q * x) i j k = expansionCoeff x (i - 2) j k := by
  rw [expansionCoeff, map_mul, expansion_q, HahnSeries.coeff_single_mul, one_mul, expansionCoeff]
  congr 1
  change toLex (i - 2, toLex (j - 0, k - 0)) = _
  rw [sub_zero, sub_zero]

/-- Multiplying by `t` shifts the exponents of `Q` and `T` by `-2` and `2`. -/
theorem expansionCoeff_t_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (t * x) i j k = expansionCoeff x (i + 2) j (k - 2) := by
  rw [expansionCoeff, map_mul, expansion_t, HahnSeries.coeff_single_mul, one_mul, expansionCoeff]
  congr 1
  change toLex (i - -2, toLex (j - 0, k - 2)) = _
  rw [sub_zero, sub_neg_eq_add]

/-- Multiplying by `t⁻¹` shifts the exponents of `Q` and `T` by `2` and `-2`. -/
theorem expansionCoeff_inv_t_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (t⁻¹ * x) i j k = expansionCoeff x (i - 2) j (k + 2) := by
  rw [expansionCoeff, map_mul, expansion_inv_t, HahnSeries.coeff_single_mul, one_mul,
    expansionCoeff]
  congr 1
  change toLex (i - 2, toLex (j - 0, k - -2)) = _
  rw [sub_zero, sub_neg_eq_add]

/-- Multiplying by `a` shifts the exponents of `Q` and `A` by `-2` and `1`. -/
theorem expansionCoeff_a_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (a * x) i j k = expansionCoeff x (i + 2) (j - 1) k := by
  rw [expansionCoeff, map_mul, expansion_a, HahnSeries.coeff_single_mul, one_mul, expansionCoeff]
  congr 1
  change toLex (i - -2, toLex (j - 1, k - 0)) = _
  rw [sub_zero, sub_neg_eq_add]

/-- The exponent of `Q²` is positive in the lexicographic order. -/
theorem exponent_q_pos : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) < toLex (2, toLex (0, 0)) := by
  decide

/-- The expansion of `(1 - q)⁻¹` is the inverse of `1 - Q²`. -/
theorem expansion_inv_one_sub_q :
    expansion (1 - q)⁻¹ = (1 - HahnSeries.single (toLex (2, toLex (0, 0))) (1 : ℚ))⁻¹ := by
  rw [map_inv₀, map_sub, map_one, expansion_q]

/-- The exponents `(i, j, k)` that are natural multiples of the exponent of `Q²`. -/
theorem exists_eq_nsmul_exponent_q_iff (i j k : ℤ) :
    (∃ n : ℕ, (toLex (i, toLex (j, k)) : ℤ ×ₗ ℤ ×ₗ ℤ) = n • toLex (2, toLex (0, 0))) ↔
      (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 := by
  have key : ∀ n : ℕ, (n • toLex (2, toLex (0, 0)) : ℤ ×ₗ ℤ ×ₗ ℤ) =
      toLex ((n : ℤ) * 2, toLex (0, 0)) := by
    intro n
    change toLex (n • (2 : ℤ), toLex (n • (0 : ℤ), n • (0 : ℤ))) = _
    simp
  constructor
  · rintro ⟨n, h⟩
    rw [key] at h
    have h1 := congrArg (fun x => (ofLex x).1) h
    have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) h
    have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) h
    simp only [ofLex_toLex] at h1 h2 h3
    exact ⟨⟨by omega, ⟨n, by omega⟩⟩, h2, h3⟩
  · rintro ⟨⟨h0, m, hm⟩, rfl, rfl⟩
    refine ⟨m.toNat, ?_⟩
    rw [key]
    have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    rw [this]
    congr 2
    omega

/-- The expansion of `(1 - q)⁻¹` is `1 + Q² + Q⁴ + ⋯`. -/
theorem expansionCoeff_inv_one_sub_q (i j k : ℤ) :
    expansionCoeff (1 - q)⁻¹ i j k = if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  classical
  rw [expansionCoeff, expansion_inv_one_sub_q, HahnSeries.coeff_inv_one_sub_single exponent_q_pos]
  exact if_congr (exists_eq_nsmul_exponent_q_iff i j k) rfl rfl

/-- Dividing by `1 - q`: the coefficient of the quotient at `Q ^ i` is the coefficient of the
dividend there plus the coefficient of the quotient at `Q ^ (i - 2)`. -/
theorem expansionCoeff_mul_inv_one_sub_q (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff (x * (1 - q)⁻¹) i j k =
      expansionCoeff x i j k + expansionCoeff (x * (1 - q)⁻¹) (i - 2) j k := by
  rw [expansionCoeff, map_mul, expansion_inv_one_sub_q,
    HahnSeries.coeff_mul_inv_one_sub_single _ exponent_q_pos, expansionCoeff, expansionCoeff,
    map_mul, expansion_inv_one_sub_q]
  congr 2
  change toLex (i - 2, toLex (j - 0, k - 0)) = _
  rw [sub_zero, sub_zero]

/-- The coefficient at `Q ^ i * A ^ j * T ^ k` of the monomial `Q ^ i' * A ^ j' * T ^ k'` with
coefficient `c`. -/
theorem coeff_single_toLex (i j k i' j' k' : ℤ) (c : ℚ) :
    (HahnSeries.single (toLex (i', toLex (j', k')) : ℤ ×ₗ ℤ ×ₗ ℤ) c).coeff
      (toLex (i, toLex (j, k))) = if i = i' ∧ j = j' ∧ k = k' then c else 0 := by
  have hiff : (toLex (i, toLex (j, k)) : ℤ ×ₗ ℤ ×ₗ ℤ) = toLex (i', toLex (j', k')) ↔
      i = i' ∧ j = j' ∧ k = k' := by
    constructor
    · intro h
      have h1 := congrArg (fun x => (ofLex x).1) h
      have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) h
      have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) h
      exact ⟨h1, h2, h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  rw [HahnSeries.coeff_single]
  by_cases h : i = i' ∧ j = j' ∧ k = k'
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.mp h')]

/-- The exponents that occur in expansions of elements of `ℕ[q, t^{±1}, a, (1 - q)⁻¹]`: even
powers of `Q`, nonnegative powers of `A`, even powers of `T`. -/
def evenExponents : AddSubmonoid (ℤ ×ₗ ℤ ×ₗ ℤ) where
  carrier := {g | Even (ofLex g).1 ∧ 0 ≤ (ofLex (ofLex g).2).1 ∧ Even (ofLex (ofLex g).2).2}
  zero_mem' := ⟨Even.zero, le_rfl, Even.zero⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    exact ⟨hx1.add hy1, add_nonneg hx2 hy2, hx3.add hy3⟩

/-- The expansion of an element of `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` has natural numbers as
coefficients and only even powers of `Q`, nonnegative powers of `A` and even powers of `T`. -/
theorem expansion_mem_coeffSubsemiring {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ coeffSemiring) :
    expansion x ∈ HahnSeries.coeffSubsemiring (Nat.castRingHom ℚ).rangeS evenExponents := by
  have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
  have hm2 : Even (-2 : ℤ) := ⟨-1, rfl⟩
  have hle : coeffSemiring ≤
      (HahnSeries.coeffSubsemiring (Nat.castRingHom ℚ).rangeS evenExponents).comap expansion := by
    refine Subsemiring.closure_le.mpr ?_
    rintro y (rfl | rfl | rfl | rfl | rfl)
    · rw [SetLike.mem_coe, Subsemiring.mem_comap, expansion_q]
      exact HahnSeries.single_mem_coeffSubsemiring (one_mem _) ⟨h2, le_rfl, Even.zero⟩
    · rw [SetLike.mem_coe, Subsemiring.mem_comap, expansion_t]
      exact HahnSeries.single_mem_coeffSubsemiring (one_mem _) ⟨hm2, le_rfl, h2⟩
    · rw [SetLike.mem_coe, Subsemiring.mem_comap, expansion_inv_t]
      exact HahnSeries.single_mem_coeffSubsemiring (one_mem _) ⟨h2, le_rfl, hm2⟩
    · rw [SetLike.mem_coe, Subsemiring.mem_comap, expansion_a]
      exact HahnSeries.single_mem_coeffSubsemiring (one_mem _) ⟨hm2, zero_le_one, Even.zero⟩
    · rw [SetLike.mem_coe, Subsemiring.mem_comap, expansion_inv_one_sub_q]
      exact HahnSeries.inv_one_sub_single_mem_coeffSubsemiring exponent_q_pos
        ⟨h2, le_rfl, Even.zero⟩
  exact hle hx

/-- On `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` every coefficient of the expansion is a natural number. -/
theorem exists_expansionCoeff_eq_natCast {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ coeffSemiring) (i j k : ℤ) : ∃ n : ℕ, expansionCoeff x i j k = n := by
  obtain ⟨n, hn⟩ := (expansion_mem_coeffSubsemiring hx (toLex (i, toLex (j, k)))).1
  exact ⟨n, hn.symm⟩

/-- On `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` the expansion has only even powers of `T`. -/
theorem expansionCoeff_eq_zero_of_not_even {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ coeffSemiring) (i j : ℤ) {k : ℤ} (hk : ¬ Even k) : expansionCoeff x i j k = 0 := by
  by_contra h
  exact hk ((expansion_mem_coeffSubsemiring hx (toLex (i, toLex (j, k)))).2 h).2.2

/-- The coefficients of the expansion of a power of `(1 - q)⁻¹` vanish away from the
nonnegative even powers of `Q`. -/
theorem expansionCoeff_inv_one_sub_q_pow_eq_zero (r : ℕ) {i j k : ℤ}
    (h : ¬ ((0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0)) : expansionCoeff ((1 - q)⁻¹ ^ r) i j k = 0 := by
  classical
  by_contra hne
  have hmem : expansion ((1 - q)⁻¹ ^ r) ∈ HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ)
      (AddSubmonoid.multiples (toLex (2, toLex (0, 0)) : ℤ ×ₗ ℤ ×ₗ ℤ)) := by
    rw [map_pow, expansion_inv_one_sub_q]
    exact pow_mem (HahnSeries.inv_one_sub_single_mem_coeffSubsemiring exponent_q_pos
      (AddSubmonoid.mem_multiples _)) r
  obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp ((hmem (toLex (i, toLex (j, k)))).2 hne)
  exact h ((exists_eq_nsmul_exponent_q_iff i j k).mp ⟨n, hn.symm⟩)

/-- The coefficient of `Q ^ (2 n)` in the expansion of `(1 - q)⁻¹ ^ (r + 1)` is the binomial
coefficient `(n + r).choose r`. -/
theorem expansionCoeff_inv_one_sub_q_pow_two_mul (r n : ℕ) :
    expansionCoeff ((1 - q)⁻¹ ^ (r + 1)) (2 * n) 0 0 = (n + r).choose r := by
  induction r generalizing n with
  | zero =>
    rw [zero_add, pow_one, expansionCoeff_inv_one_sub_q, if_pos]
    · simp
    · exact ⟨⟨by positivity, ⟨n, by ring⟩⟩, rfl, rfl⟩
  | succ r ihr =>
    induction n with
    | zero =>
      rw [pow_succ, expansionCoeff_mul_inv_one_sub_q, ← pow_succ,
        expansionCoeff_inv_one_sub_q_pow_eq_zero (r + 1 + 1) (by omega), add_zero]
      have := ihr 0
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.choose_self, Nat.cast_one] at this ⊢
      exact this
    | succ n ihn =>
      rw [pow_succ, expansionCoeff_mul_inv_one_sub_q, ← pow_succ, ihr (n + 1)]
      have h2 : (2 * ((n + 1 : ℕ) : ℤ) - 2) = 2 * (n : ℤ) := by push_cast; ring
      rw [h2, ihn]
      have h3 : (n + 1 + (r + 1)).choose (r + 1) =
          (n + 1 + r).choose r + (n + (r + 1)).choose (r + 1) := by
        rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by ring, Nat.choose_succ_succ,
          show n + 1 + r = n + (r + 1) by ring]
      rw [h3]
      push_cast
      ring

/-- The expansion of `(1 - q)⁻¹ ^ (r + 1)`: the coefficient of `Q ^ i` for `i` even and
nonnegative is the binomial coefficient `(i / 2 + r).choose r`, and all other coefficients
vanish. -/
theorem expansionCoeff_inv_one_sub_q_pow (r : ℕ) (i j k : ℤ) :
    expansionCoeff ((1 - q)⁻¹ ^ (r + 1)) i j k =
      if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then (((i / 2).toNat + r).choose r : ℚ) else 0 := by
  split_ifs with h
  · obtain ⟨⟨h0, m, hm⟩, rfl, rfl⟩ := h
    have hi : i = 2 * ((i / 2).toNat : ℕ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    conv_lhs => rw [hi]
    exact expansionCoeff_inv_one_sub_q_pow_two_mul r _
  · exact expansionCoeff_inv_one_sub_q_pow_eq_zero (r + 1) h

/-- An integer power of a monomial with coefficient `1` is a monomial. -/
theorem single_one_zpow (g : ℤ ×ₗ ℤ ×ₗ ℤ) (n : ℤ) :
    (HahnSeries.single g (1 : ℚ)) ^ n = HahnSeries.single (n • g) 1 := by
  cases n with
  | ofNat n => simp [HahnSeries.single_pow]
  | negSucc n =>
    rw [zpow_negSucc, HahnSeries.single_pow, one_pow, HahnSeries.inv_single, inv_one, negSucc_zsmul]

/-- The expansion of the monomial `q ^ α * t ^ β * a ^ γ` is the monomial
`Q ^ (2 α - 2 β - 2 γ) * A ^ γ * T ^ (2 β)`. -/
theorem expansion_monomial (α γ : ℕ) (β : ℤ) :
    expansion (q ^ α * t ^ β * a ^ γ) =
      HahnSeries.single (toLex (2 * (α : ℤ) - 2 * β - 2 * γ, toLex ((γ : ℤ), 2 * β))) 1 := by
  have key : (α • toLex (2, toLex (0, 0)) + β • toLex (-2, toLex (0, 2)) +
      γ • toLex (-2, toLex (1, 0)) : ℤ ×ₗ ℤ ×ₗ ℤ) =
      toLex (2 * (α : ℤ) - 2 * β - 2 * γ, toLex ((γ : ℤ), 2 * β)) := by
    change toLex (α • (2 : ℤ) + β • (-2 : ℤ) + γ • (-2 : ℤ),
      toLex (α • (0 : ℤ) + β • (0 : ℤ) + γ • (1 : ℤ),
        α • (0 : ℤ) + β • (2 : ℤ) + γ • (0 : ℤ))) = _
    simp only [nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    rw [mul_comm β 2]
    congr 2
    ring
  rw [map_mul, map_mul, map_pow, map_zpow₀, map_pow, expansion_q, expansion_t, expansion_a,
    HahnSeries.single_pow, HahnSeries.single_pow, single_one_zpow, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, one_pow, one_pow, mul_one, mul_one, key]

/-- Multiplying by the monomial `q ^ α * t ^ β * a ^ γ` shifts the exponents of `Q`, `A`, `T` by
`2 α - 2 β - 2 γ`, `γ` and `2 β`. -/
theorem expansionCoeff_monomial_mul (α γ : ℕ) (β : ℤ)
    (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (q ^ α * t ^ β * a ^ γ * x) i j k =
      expansionCoeff x (i - (2 * α - 2 * β - 2 * γ)) (j - γ) (k - 2 * β) := by
  rw [expansionCoeff, map_mul, expansion_monomial, HahnSeries.coeff_single_mul, one_mul,
    expansionCoeff]
  rfl

/-- The expansion of `q ^ α * t ^ β * a ^ γ * (1 - q)⁻¹ ^ (r + 1)`: in the powers
`A ^ γ * T ^ (2 β)`, the coefficient of `Q ^ i` for `i` of the parity of zero and at least
`2 α - 2 β - 2 γ` is a binomial coefficient; all other coefficients vanish. -/
theorem expansionCoeff_monomial_mul_inv_one_sub_q_pow (α γ : ℕ) (β : ℤ) (r : ℕ) (i j k : ℤ) :
    expansionCoeff (q ^ α * t ^ β * a ^ γ * (1 - q)⁻¹ ^ (r + 1)) i j k =
      if (2 * (α : ℤ) - 2 * β - 2 * γ ≤ i ∧ Even i) ∧ j = γ ∧ k = 2 * β then
        ((((i - (2 * (α : ℤ) - 2 * β - 2 * γ)) / 2).toNat + r).choose r : ℚ) else 0 := by
  rw [expansionCoeff_monomial_mul, expansionCoeff_inv_one_sub_q_pow]
  refine if_congr ?_ rfl rfl
  rw [Int.even_iff, Int.even_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-! ### Differences, finite sums and multiples -/

/-- The coefficients of a difference are the differences of the coefficients. -/
theorem expansionCoeff_sub (x y : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (x - y) i j k = expansionCoeff x i j k - expansionCoeff y i j k := by
  rw [sub_eq_add_neg, expansionCoeff_add, expansionCoeff_neg, sub_eq_add_neg]

/-- The coefficients of a finite sum are the sums of the coefficients. -/
theorem expansionCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (∑ x ∈ s, f x) i j k = ∑ x ∈ s, expansionCoeff (f x) i j k := by
  simp only [expansionCoeff, map_sum, HahnSeries.coeff_sum]

/-- Multiplying by a natural number multiplies the coefficients. -/
theorem expansionCoeff_natCast_mul (c : ℕ) (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) : expansionCoeff (c * x) i j k = c * expansionCoeff x i j k := by
  induction c with
  | zero => simp [expansionCoeff_zero]
  | succ c ih =>
    rw [Nat.cast_succ, add_mul, one_mul, expansionCoeff_add, ih]
    push_cast
    ring

/-- Multiplying by `t⁻¹ ^ n` shifts the exponents of `Q` and `T` by `2 n` and `-2 n`. -/
theorem expansionCoeff_inv_t_pow_mul (n : ℕ) (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff (t⁻¹ ^ n * x) i j k = expansionCoeff x (i - 2 * n) j (k + 2 * n) := by
  induction n generalizing i k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, expansionCoeff_inv_t_mul, ih]
    congr 1 <;> push_cast <;> ring

/-! ### The unlink -/

/-- The expansion of `((1 + a) / (1 - q)) ^ n`, the graded rank of the Hochschild cohomology of
the polynomial ring in `n` variables of degree `Q²`: the coefficient of `Q ^ i * A ^ j` is the
number of `j`-element sets of variables times the number of monomials of degree `i / 2 + j` in
`n` variables, and no power of `T` occurs. -/
theorem expansionCoeff_unknot_pow (n : ℕ) (i j k : ℤ) :
    expansionCoeff (((1 + a) / (1 - q)) ^ n) i j k =
      if k = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i then
        (n.choose j.toNat * Nat.multichoose n ((i + 2 * j) / 2).toNat : ℚ) else 0 := by
  cases n with
  | zero =>
    rw [pow_zero, expansionCoeff_one]
    by_cases h : i = 0 ∧ j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · rw [if_neg h]
      split_ifs with h'
      · obtain ⟨hk, hj, hij, ⟨c, hc⟩⟩ := h'
        by_cases hj0 : j = 0
        · have hd : ((i + 2 * j) / 2).toNat ≠ 0 := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hd
          rw [hd, Nat.multichoose_zero_succ]
          simp
        · have he : j.toNat ≠ 0 := by omega
          obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero he
          rw [he, Nat.choose_zero_succ]
          simp
      · rfl
  | succ r =>
    have h : ((1 + a) / (1 - q)) ^ (r + 1) = ∑ γ ∈ Finset.range (r + 1 + 1),
        (((r + 1).choose γ : ℕ) : FractionRing (MvPolynomial (Fin 3) ℚ)) *
          (q ^ 0 * t ^ (0 : ℤ) * a ^ γ * (1 - q)⁻¹ ^ (r + 1)) := by
      rw [div_eq_mul_inv, mul_pow, add_comm 1 a, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [one_pow, mul_one, pow_zero, zpow_zero, one_mul]
      ring
    rw [h, expansionCoeff_finset_sum]
    simp only [expansionCoeff_natCast_mul, expansionCoeff_monomial_mul_inv_one_sub_q_pow]
    have hsub : ∀ x : ℕ, i - (2 * ((0 : ℕ) : ℤ) - 2 * 0 - 2 * (x : ℤ)) = i + 2 * x := by
      intro x
      push_cast
      ring
    have hle : ∀ x : ℕ, 2 * ((0 : ℕ) : ℤ) - 2 * 0 - 2 * (x : ℤ) ≤ i ↔ 0 ≤ i + 2 * x := by
      intro x
      push_cast
      constructor <;> intro h' <;> linarith
    simp only [hsub, hle]
    simp only [mul_zero]
    by_cases hj : 0 ≤ j
    · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [Finset.sum_eq_single e]
      · simp only [Int.toNat_natCast, Nat.multichoose_eq, true_and]
        have hch : ∀ d : ℕ, (r + 1 + d - 1).choose d = (d + r).choose r := by
          intro d
          rw [show r + 1 + d - 1 = d + r by omega, Nat.choose_symm_add]
        rw [hch]
        by_cases hc : k = 0 ∧ 0 ≤ i + 2 * (e : ℤ) ∧ Even i
        · rw [if_pos ⟨⟨hc.2.1, hc.2.2⟩, hc.1⟩, if_pos ⟨hc.1, hj, hc.2.1, hc.2.2⟩]
        · rw [if_neg fun h' => hc ⟨h'.2, h'.1.1, h'.1.2⟩,
            if_neg fun h' => hc ⟨h'.1, h'.2.2.1, h'.2.2.2⟩, mul_zero]
      · intro b _ hb
        rw [if_neg fun h' => hb (Nat.cast_injective h'.2.1).symm, mul_zero]
      · intro he
        rw [Nat.choose_eq_zero_of_lt (by simpa using he)]
        simp
    · rw [if_neg fun h' => hj h'.2.1]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨-, rfl, -⟩
      exact hj (Int.natCast_nonneg x)

/-! ### The torus link `T(4, 6)` -/

/-- The value `p(0000, 000000)` of Example 1.3 of Hogancamp and Mellit, written as `t⁻⁸` times a
sum and difference of monomials `q ^ α * t ^ β * a ^ γ * (1 - q)⁻²`, each of which has a known
expansion. -/
theorem poly_torus_four_six_eq_monomials :
    poly [false, false, false, false] [false, false, false, false, false, false] =
      t⁻¹ ^ (8 : ℕ) * (
      q ^ (8 : ℕ) * t ^ (0 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (8 : ℕ) * t ^ (1 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (7 : ℕ) * t ^ (1 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (7 : ℕ) * t ^ (2 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (6 : ℕ) * t ^ (1 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (6 : ℕ) * t ^ (3 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (1 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (4 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (3 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (5 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (4 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (6 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (7 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (5 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (6 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (7 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (1 : ℕ) * t ^ (8 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (8 : ℤ) * a ^ (0 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (8 : ℕ) * t ^ (0 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (8 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (7 : ℕ) * t ^ (0 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (7 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (6 : ℕ) * t ^ (0 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (6 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (6 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (6 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (0 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (1 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (6 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (2 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (6 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (7 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (3 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (6 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (1 : ℕ) * t ^ (8 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (5 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (6 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (7 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (8 : ℤ) * a ^ (1 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (7 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (7 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (6 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (6 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (0 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (5 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (1 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (5 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (6 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (2 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (1 : ℕ) * t ^ (7 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (3 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (4 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (5 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (5 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (6 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (7 : ℤ) * a ^ (2 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (5 : ℕ) * t ^ (0 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (5 : ℕ) * t ^ (1 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (4 : ℕ) * t ^ (0 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (4 : ℕ) * t ^ (2 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (0 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (3 : ℕ) * t ^ (1 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (2 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (3 : ℕ) * t ^ (3 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (0 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (1 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (3 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (4 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (1 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (2 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (3 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (1 : ℕ) * t ^ (5 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (2 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (3 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (4 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (5 : ℤ) * a ^ (3 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (2 : ℕ) * t ^ (0 : ℤ) * a ^ (4 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (2 : ℕ) * t ^ (1 : ℤ) * a ^ (4 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (1 : ℕ) * t ^ (1 : ℤ) * a ^ (4 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      - q ^ (1 : ℕ) * t ^ (2 : ℤ) * a ^ (4 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)
      + q ^ (0 : ℕ) * t ^ (2 : ℤ) * a ^ (4 : ℕ) * (1 - q)⁻¹ ^ (1 + 1 : ℕ)) := by
  rw [poly_torus_four_six, div_eq_mul_inv, ← inv_pow]
  simp only [zpow_ofNat]
  generalize (1 - q)⁻¹ = v
  generalize t⁻¹ = u
  ring

/-- Some coefficients of the expansion of `p(0000, 000000)`, the graded rank of the homology of
the torus link `T(4, 6)` in Example 1.3 of Hogancamp and Mellit: the lowest term `1`, the term
`q⁸ t⁻⁸ = Q³² T⁻¹⁶` of lowest homological degree, three coefficients that are sums of several
monomials of the numerator with both signs, and a vanishing coefficient. -/
theorem expansionCoeff_poly_torus_four_six :
    expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) 0 0 0 = 1 ∧
      expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) 32 0 (-16) = 1 ∧
      expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) 28 0 (-14) = 6 ∧
      expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) 22 1 (-14) = 11 ∧
      expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) 12 4 (-16) = 1 ∧
      expansionCoeff (poly [false, false, false, false]
        [false, false, false, false, false, false]) (-2) 0 0 = 0 := by
  rw [poly_torus_four_six_eq_monomials]
  simp only [expansionCoeff_inv_t_pow_mul, expansionCoeff_add, expansionCoeff_sub,
    expansionCoeff_monomial_mul_inv_one_sub_q_pow]
  norm_num [Int.even_iff, show Int.toNat 2 = 2 from rfl]

end HogancampMellit

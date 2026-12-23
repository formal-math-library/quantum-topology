import Canon.NumberTheory.GreenTao.Majorant

open scoped BigOperators ArithmeticFunction.Moebius

namespace Nat

/-- Values: `W(5) = W(6) = 2 · 3 · 5 = 30` (the prime `5 ≤ w` counts), `W(7) = 210`, and `W = 1`
for `w < 2` (`w = 1`, `w = -3`).
Catalogue: nt-con-w-trick. -/
theorem wTrickModulus_values :
    wTrickModulus 5 = 30 ∧ wTrickModulus 6 = 30 ∧ wTrickModulus 7 = 210 ∧ wTrickModulus 1 = 1 ∧
      wTrickModulus (-3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wTrickModulus, Nat.floor_ofNat]; decide
  · rw [wTrickModulus, Nat.floor_ofNat]; decide
  · rw [wTrickModulus, Nat.floor_ofNat]; decide
  · rw [wTrickModulus, Nat.floor_one]; decide
  · rw [wTrickModulus, Nat.floor_of_nonpos (by norm_num)]; decide

/-- Every prime `p ≤ w` divides `W`, including `p = w`.
Catalogue: nt-con-w-trick. -/
theorem prime_dvd_wTrickModulus {w : ℝ} {p : ℕ} (hp : p.Prime) (hpw : (p : ℝ) ≤ w) :
    p ∣ wTrickModulus w :=
  Finset.dvd_prod_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hpw)), hp⟩)

end Nat

namespace ArithmeticFunction

/-- Agreement with Mathlib's `Λ`: when `W n + 1` is prime, `Λ̃(n) = (φ(W)/W) Λ(W n + 1)`.
Catalogue: nt-def-w-tricked-von-mangoldt-function. -/
theorem wTrickedVonMangoldt_eq_of_prime (w : ℝ) (n : ℕ)
    (h : (Nat.wTrickModulus w * n + 1).Prime) :
    wTrickedVonMangoldt w n = ((Nat.wTrickModulus w).totient / Nat.wTrickModulus w : ℝ) *
      Λ (Nat.wTrickModulus w * n + 1) := by
  rw [vonMangoldt_apply_prime h]
  exact if_pos h

/-- At `w = 2` (`W = 2`): `Λ̃(1) = (φ(2)/2) log 3 = (log 3)/2`, since `3` is prime, and
`Λ̃(4) = 0`, since `9 = 3²` is a prime power but not a prime (while `Λ(9) = log 3`).
Catalogue: nt-def-w-tricked-von-mangoldt-function. -/
theorem wTrickedVonMangoldt_two_values :
    wTrickedVonMangoldt 2 1 = Real.log 3 / 2 ∧ wTrickedVonMangoldt 2 4 = 0 := by
  have hW : Nat.wTrickModulus 2 = 2 := by rw [Nat.wTrickModulus, Nat.floor_ofNat]; decide
  refine ⟨?_, if_neg (by rw [hW]; decide)⟩
  rw [wTrickedVonMangoldt_eq_of_prime 2 1 (by rw [hW]; decide), hW,
    vonMangoldt_apply_prime (by decide : (2 * 1 + 1).Prime), Nat.totient_two]
  norm_num
  ring

/-- Small truncation: for `1 ≤ R < 2` only `d = 1` survives, so `Λ_R(n) = log R` for `n ≥ 1`.
Catalogue: nt-def-goldston-y-ld-r-m-truncated-divisor-sum. -/
theorem goldstonYildirimSum_of_lt_two {R : ℝ} (h1 : 1 ≤ R) (h2 : R < 2) {n : ℕ} (hn : n ≠ 0) :
    goldstonYildirimSum R n = Real.log R := by
  have hfilter : (n.divisors.filter fun d : ℕ => (d : ℝ) ≤ R) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, hdR⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hn (Nat.eq_zero_of_zero_dvd hd)
      have hd2 : (d : ℝ) < 2 := lt_of_le_of_lt hdR h2
      have : d < 2 := by exact_mod_cast hd2
      omega
    · rintro rfl
      exact ⟨⟨one_dvd n, hn⟩, by simpa only [Nat.cast_one] using h1⟩
  show ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R), (μ d : ℝ) * Real.log (R / d) = _
  rw [hfilter, Finset.sum_singleton, moebius_apply_one]
  simp only [Int.cast_one, Nat.cast_one, div_one, one_mul]

/-- Agreement with `Λ`: once `R ≥ n ≥ 2` no divisor is truncated, and
`Σ_{d ∣ n} μ(d) log(R/d) = log R · Σ_{d ∣ n} μ(d) − Σ_{d ∣ n} μ(d) log d = Λ(n)`.
Catalogue: nt-def-goldston-y-ld-r-m-truncated-divisor-sum. -/
theorem goldstonYildirimSum_eq_vonMangoldt {R : ℝ} {n : ℕ} (hn : 2 ≤ n) (hR : (n : ℝ) ≤ R) :
    goldstonYildirimSum R n = Λ n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR0 : R ≠ 0 := by linarith
  have hfilter : (n.divisors.filter fun d : ℕ => (d : ℝ) ≤ R) = n.divisors :=
    Finset.filter_true_of_mem fun d hd => le_trans (by exact_mod_cast Nat.divisor_le hd) hR
  have hsum : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, intCoe_apply, one_apply_ne (by omega : n ≠ 1)] at h
    exact h
  have hlog : ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d = -Λ n := sum_moebius_mul_log_eq
  have hterm : ∀ d ∈ n.divisors, (μ d : ℝ) * Real.log (R / d) =
      Real.log R * (μ d : ℝ) - (μ d : ℝ) * Real.log d := by
    intro d hd
    rw [Real.log_div hR0 (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
    ring
  show ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R), (μ d : ℝ) * Real.log (R / d) = _
  rw [hfilter, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hlog]
  ring

/-- Degenerate parameter: for `R < 1` no divisor `d ≥ 1` satisfies `d ≤ R`, so `Λ_R = 0`.
Catalogue: nt-def-goldston-y-ld-r-m-truncated-divisor-sum. -/
theorem goldstonYildirimSum_of_lt_one {R : ℝ} (hR : R < 1) (n : ℕ) :
    goldstonYildirimSum R n = 0 := by
  have hempty : (n.divisors.filter fun d : ℕ => (d : ℝ) ≤ R) = ∅ :=
    Finset.filter_false_of_mem fun d hd =>
      not_le.2 (lt_of_lt_of_le hR (Nat.one_le_cast.2 (Nat.pos_of_mem_divisors hd)))
  show ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R), (μ d : ℝ) * Real.log (R / d) = _
  rw [hempty, Finset.sum_empty]

end ArithmeticFunction

/-- `ω_∅(p) = 1` (the empty product), and `ω_X(p) ≤ 1` for every system, `X` and `p`.
Catalogue: nt-def-singular-series-local-factor. -/
theorem singularSeriesLocalFactor_empty_and_le_one {m t : ℕ} (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (X : Finset (Fin m)) (p : ℕ) [NeZero p] :
    singularSeriesLocalFactor L b ∅ p = 1 ∧ singularSeriesLocalFactor L b X p ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simp only [singularSeriesLocalFactor, Finset.prod_empty]
    exact Fintype.expect_const 1
  · rw [singularSeriesLocalFactor]
    refine Finset.expect_le Finset.univ_nonempty fun x _ =>
      Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_) <;> split_ifs <;> norm_num

/-- The single form `θ(x) = x` in one variable modulo `3` vanishes on one residue in three:
`ω_{0}(3) = 1/3`.
Catalogue: nt-def-singular-series-local-factor. -/
theorem singularSeriesLocalFactor_id_three :
    singularSeriesLocalFactor (m := 1) (t := 1) (fun _ _ => 1) (fun _ => 0) {0} 3 = 1 / 3 := by
  have key : ∀ F : (Fin 1 → ZMod 3) → ℝ, (∀ x, F x = if x 0 = 0 then 1 else 0) →
      𝔼 x, F x = 1 / 3 := by
    intro F hF
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) F
      (fun a => if a = 0 then (1 : ℝ) else 0) fun x => hF x]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.card_pi,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, ZMod.card, Finset.prod_const,
      Finset.card_singleton, pow_one, Nat.cast_ofNat, one_div]
  exact key _ fun x => by
    simp only [Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Int.cast_one, one_mul,
      Finset.sum_singleton, Int.cast_zero, add_zero, Finset.prod_ite_irrel, Finset.prod_const_one,
      Finset.prod_const, Finset.card_singleton, pow_one]

/-- The W-tricked form `θ(x) = 2x + 1` modulo `2` never vanishes: `ω_{0}(2) = 0` (the case
`p ∣ W` of the local factor estimate).
Catalogue: nt-def-singular-series-local-factor. -/
theorem singularSeriesLocalFactor_wTrick_two :
    singularSeriesLocalFactor (m := 1) (t := 1) (fun _ _ => 2) (fun _ => 1) {0} 2 = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [singularSeriesLocalFactor, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Int.cast_ofNat, h2, zero_mul, Finset.sum_const_zero, Int.cast_one, zero_add, one_ne_zero,
    ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one, Finset.expect_const_zero]

/-- Below the window: `ν(0) = 1` for every `k`, `w` and `N`, since `ε_k N > 0`.
Catalogue: nt-def-green-tao-majorant-measure. -/
theorem greenTaoMajorant_zero (k : ℕ) (w : ℕ+ → ℝ) (N : ℕ+) : greenTaoMajorant k w N 0 = 1 := by
  have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.2 N.pos
  have hε : (0 : ℝ) < ((2 : ℝ) ^ k * (k + 4).factorial)⁻¹ := by positivity
  simp only [greenTaoMajorant, ZMod.val_zero, Nat.cast_zero]
  rw [if_neg]
  rintro ⟨h, -⟩
  linarith [mul_pos hε hN]

/-- A concrete majorant: `k = 3`, `N = 40320 = 2³ · 7!` (so `ε_3 N = 1` and the window is
`{1, 2}`), `w ≡ 2` (`W = 2`). Then `R = 40320^{1/384} < 2`, so `Λ_R(2n + 1) = log R`, and
`ν(1) = ν(2) = (φ(2)/2) log R = log 40320 / 768`, while `ν(3) = 1`.
Catalogue: nt-def-green-tao-majorant-measure. -/
theorem greenTaoMajorant_window_values :
    greenTaoMajorant 3 (fun _ => 2) 40320 (1 : ℕ) = Real.log 40320 / 768 ∧
      greenTaoMajorant 3 (fun _ => 2) 40320 (2 : ℕ) = Real.log 40320 / 768 ∧
      greenTaoMajorant 3 (fun _ => 2) 40320 (3 : ℕ) = 1 := by
  have hW : Nat.wTrickModulus 2 = 2 := by rw [Nat.wTrickModulus, Nat.floor_ofNat]; decide
  have h7 : (((3 + 4).factorial : ℕ) : ℝ) = 5040 := by
    rw [show Nat.factorial (3 + 4 : ℕ) = 5040 from rfl]; norm_num
  have hlog : Real.log ((((40320 : ℕ+) : ℕ) : ℝ) ^ (((3 : ℕ) : ℝ) * 2 ^ (3 + 4))⁻¹) =
      Real.log 40320 / 384 := by
    rw [Real.log_rpow (by norm_num)]
    push_cast
    ring
  have hR1 : (1 : ℝ) ≤ (((40320 : ℕ+) : ℕ) : ℝ) ^ (((3 : ℕ) : ℝ) * 2 ^ (3 + 4))⁻¹ :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hR2 : (((40320 : ℕ+) : ℕ) : ℝ) ^ (((3 : ℕ) : ℝ) * 2 ^ (3 + 4))⁻¹ < 2 := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num), hlog]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 40320) (by norm_num : (40320 : ℝ) < 2 ^ 16)
    rw [Real.log_pow] at h
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold greenTaoMajorant
    dsimp only
    rw [ZMod.val_natCast_of_lt (by norm_num : 1 < ((40320 : ℕ+) : ℕ)), hW, Nat.totient_two, h7]
    split_ifs with h
    · rw [ArithmeticFunction.goldstonYildirimSum_of_lt_two hR1 hR2 (Nat.add_one_ne_zero _), hlog,
        mul_div_assoc, sq, mul_self_div_self]
      push_cast
      ring
    · exact (h ⟨by norm_num, by norm_num⟩).elim
  · unfold greenTaoMajorant
    dsimp only
    rw [ZMod.val_natCast_of_lt (by norm_num : 2 < ((40320 : ℕ+) : ℕ)), hW, Nat.totient_two, h7]
    split_ifs with h
    · rw [ArithmeticFunction.goldstonYildirimSum_of_lt_two hR1 hR2 (Nat.add_one_ne_zero _), hlog,
        mul_div_assoc, sq, mul_self_div_self]
      push_cast
      ring
    · exact (h ⟨by norm_num, by norm_num⟩).elim
  · unfold greenTaoMajorant
    dsimp only
    rw [ZMod.val_natCast_of_lt (by norm_num : 3 < ((40320 : ℕ+) : ℕ)), h7]
    split_ifs with h
    · norm_num at h
    · rfl

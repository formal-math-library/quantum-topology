import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Embedding
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.PowerSeries.Log

open Polynomial TensorProduct
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime] {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]

/-- In a normed `ℚ_p`-algebra `K̄`, `‖p^s‖ = 1` only for `s = 0`. -/
theorem norm_natCast_prime_zpow_eq_one_iff (s : ℤ) : ‖(p : Kbar) ^ s‖ = 1 ↔ s = 0 := by
  have hp : ‖(p : Kbar)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] Kbar), norm_algebraMap', Padic.norm_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_zpow, hp]
  exact zpow_eq_one_iff_right₀ (by positivity) (inv_lt_one_of_one_lt₀ h1).ne

/-- `p ≠ 0` in `K̄`. -/
theorem natCast_prime_ne_zero : (p : Kbar) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[p] Kbar)]
  exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- The prolongation fixed by `c` takes the value `c` at `p`, for any `L` with `L 1 = 0`.
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_natCast (L : Kbar → Kbar) (hL : L 1 = 0) (c : Kbar) :
    logExtension p L c (p : Kbar) = c := by
  have hp0 := natCast_prime_ne_zero (Kbar := Kbar) p
  have h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖(p : Kbar) ^ r / (p : Kbar) ^ s‖ = 1 :=
    ⟨1, one_pos, 1, by rw [pow_one, zpow_one, div_self hp0, norm_one]⟩
  obtain ⟨r, hr, s, hs, heq⟩ : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖(p : Kbar) ^ r / (p : Kbar) ^ s‖ = 1 ∧
      logExtension p L c p =
        (r : Kbar)⁻¹ * ((s : Kbar) * c + L ((p : Kbar) ^ r / (p : Kbar) ^ s)) := by
    rw [logExtension, dif_pos h]
    exact ⟨_, h.choose_spec.1, _, h.choose_spec.2.choose_spec, rfl⟩
  rw [← zpow_natCast, ← zpow_sub₀ hp0, norm_natCast_prime_zpow_eq_one_iff] at hs
  obtain rfl : s = (r : ℤ) := by omega
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Kbar).injective
  rw [heq, zpow_natCast, div_self (pow_ne_zero _ hp0), hL, add_zero, Int.cast_natCast, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hr.ne'), one_mul]

/-- Agreement: on a unit `x` (`‖x‖ = 1`) the prolongation is `L x`, for `L` with `L(x^r) = r L(x)`.
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_of_norm_eq_one (L : Kbar → Kbar) (c x : Kbar) (hx : ‖x‖ = 1)
    (hL : ∀ r : ℕ, L (x ^ r) = r * L x) : logExtension p L c x = L x := by
  have h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1 :=
    ⟨1, one_pos, 0, by rw [pow_one, zpow_zero, div_one, hx]⟩
  obtain ⟨r, hr, s, hs, heq⟩ : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1 ∧
      logExtension p L c x = (r : Kbar)⁻¹ * ((s : Kbar) * c + L (x ^ r / (p : Kbar) ^ s)) := by
    rw [logExtension, dif_pos h]
    exact ⟨_, h.choose_spec.1, _, h.choose_spec.2.choose_spec, rfl⟩
  rw [norm_div, norm_pow, hx, one_pow, one_div, inv_eq_one,
    norm_natCast_prime_zpow_eq_one_iff] at hs
  subst hs
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Kbar).injective
  rw [heq, zpow_zero, div_one, hL, Int.cast_zero, zero_mul, zero_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hr.ne'), one_mul]

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] Kbar] in
/-- Degenerate: the prolongation takes the junk value `0` at `x = 0`, where no `r, s` exist.
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_zero (L : Kbar → Kbar) (c : Kbar) : logExtension p L c 0 = 0 := by
  rw [logExtension, dif_neg]
  rintro ⟨r, hr, s, hs⟩
  rw [zero_pow hr.ne', zero_div, norm_zero] at hs
  exact zero_ne_one hs

variable {G : Type} [Group G] [MulSemiringAction G Kbar]

/-- A `GaloisLogarithm` vanishes at `1`. -/
theorem galoisLogarithm_toFun_one (log : GaloisLogarithm p Kbar G) : log.toFun 1 = 0 := by
  have := log.map_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  linear_combination -this

/-- Characterisation: a `G`-equivariant extension `log` is the prolongation of itself fixed by
`c = log p` (choosing the extension amounts to choosing `log p`), wherever `r, s` exist.
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_toFun (log : GaloisLogarithm p Kbar G) (x : Kbar)
    (h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1) :
    logExtension p log.toFun (log.toFun p) x = log.toFun x := by
  obtain ⟨r, hr, s, hs, heq⟩ : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1 ∧
      logExtension p log.toFun (log.toFun p) x = (r : Kbar)⁻¹ *
        ((s : Kbar) * log.toFun p + log.toFun (x ^ r / (p : Kbar) ^ s)) := by
    rw [logExtension, dif_pos h]
    exact ⟨_, h.choose_spec.1, _, h.choose_spec.2.choose_spec, rfl⟩
  have hp0 := natCast_prime_ne_zero (Kbar := Kbar) p
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne', zero_div, norm_zero] at hs
    exact zero_ne_one hs
  have h1 := galoisLogarithm_toFun_one p log
  have hdiv : ∀ a b : Kbar, a ≠ 0 → b ≠ 0 → log.toFun (a / b) = log.toFun a - log.toFun b := by
    intro a b ha hb
    have := log.map_mul (a / b) b (div_ne_zero ha hb) hb
    rw [div_mul_cancel₀ a hb] at this
    linear_combination -this
  have hpow : ∀ a : Kbar, a ≠ 0 → ∀ n : ℕ, log.toFun (a ^ n) = n * log.toFun a := by
    intro a ha n
    induction n with
    | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, log.map_mul _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]
      ring
  have hzpow : ∀ s : ℤ, log.toFun ((p : Kbar) ^ s) = s * log.toFun p := by
    intro s
    cases s with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hpow _ hp0, Int.cast_natCast]
    | negSucc n =>
      rw [zpow_negSucc, ← one_div, hdiv _ _ one_ne_zero (pow_ne_zero _ hp0), h1, hpow _ hp0,
        Int.cast_negSucc]
      push_cast
      ring
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Kbar).injective
  rw [heq, hdiv _ _ (pow_ne_zero _ hx0) (zpow_ne_zero _ hp0), hpow _ hx0, hzpow,
    show (s : Kbar) * log.toFun p + (r * log.toFun x - s * log.toFun p) = r * log.toFun x by ring,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hr.ne'), one_mul]

/-- `log(x^r/p^s) = r log x − s log p` for a `GaloisLogarithm` and `x ≠ 0`. -/
theorem galoisLogarithm_toFun_pow_div_zpow (log : GaloisLogarithm p Kbar G) {x : Kbar}
    (hx : x ≠ 0) (r : ℕ) (s : ℤ) :
    log.toFun (x ^ r / (p : Kbar) ^ s) = r * log.toFun x - s * log.toFun p := by
  have hp0 := natCast_prime_ne_zero (Kbar := Kbar) p
  have h1 := galoisLogarithm_toFun_one p log
  have hdiv : ∀ a b : Kbar, a ≠ 0 → b ≠ 0 → log.toFun (a / b) = log.toFun a - log.toFun b := by
    intro a b ha hb
    have := log.map_mul (a / b) b (div_ne_zero ha hb) hb
    rw [div_mul_cancel₀ a hb] at this
    linear_combination -this
  have hpow : ∀ a : Kbar, a ≠ 0 → ∀ n : ℕ, log.toFun (a ^ n) = n * log.toFun a := by
    intro a ha n
    induction n with
    | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, log.map_mul _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]
      ring
  have hzpow : ∀ s : ℤ, log.toFun ((p : Kbar) ^ s) = s * log.toFun p := by
    intro s
    cases s with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hpow _ hp0, Int.cast_natCast]
    | negSucc n =>
      rw [zpow_negSucc, ← one_div, hdiv _ _ one_ne_zero (pow_ne_zero _ hp0), h1, hpow _ hp0,
        Int.cast_negSucc]
      push_cast
      ring
  rw [hdiv _ _ (pow_ne_zero _ hx) (zpow_ne_zero _ hp0), hpow _ hx, hzpow]

/-- Built on a `GaloisLogarithm`, the prolongation fixed by `c` is
`log x + (s/r)(c − log p)` at every admissible `(r, s)`, whichever pair the definition chose. -/
theorem logExtension_galoisLogarithm_eq (log : GaloisLogarithm p Kbar G) (c x : Kbar) (r : ℕ)
    (hr : 0 < r) (s : ℤ) (hs : ‖x ^ r / (p : Kbar) ^ s‖ = 1) :
    logExtension p log.toFun c x = log.toFun x + (s : Kbar) / r * (c - log.toFun p) := by
  have h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1 := ⟨r, hr, s, hs⟩
  obtain ⟨r₀, hr₀, s₀, hs₀, heq⟩ : ∃ r₀ : ℕ, 0 < r₀ ∧ ∃ s₀ : ℤ,
      ‖x ^ r₀ / (p : Kbar) ^ s₀‖ = 1 ∧ logExtension p log.toFun c x =
        (r₀ : Kbar)⁻¹ * ((s₀ : Kbar) * c + log.toFun (x ^ r₀ / (p : Kbar) ^ s₀)) := by
    rw [logExtension, dif_pos h]
    exact ⟨_, h.choose_spec.1, _, h.choose_spec.2.choose_spec, rfl⟩
  have hp0 := natCast_prime_ne_zero (Kbar := Kbar) p
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne', zero_div, norm_zero] at hs
    exact zero_ne_one hs
  have hn : ∀ (r : ℕ) (s : ℤ), ‖x ^ r / (p : Kbar) ^ s‖ = 1 →
      ‖x‖ ^ (r : ℤ) = ‖(p : Kbar)‖ ^ s := by
    intro r s h
    rwa [norm_div, norm_pow, norm_zpow,
      div_eq_one_iff_eq (zpow_ne_zero _ (norm_ne_zero_iff.2 hp0)), ← zpow_natCast] at h
  have hsr : s₀ * (r : ℤ) = s * r₀ := by
    have hP : ‖(p : Kbar)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] Kbar), norm_algebraMap', Padic.norm_p]
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    refine zpow_right_injective₀ (norm_pos_iff.2 hp0)
      (by rw [hP]; exact (inv_lt_one_of_one_lt₀ h1).ne) ?_
    simp only
    rw [zpow_mul, ← hn r₀ s₀ hs₀, zpow_mul ‖(p : Kbar)‖, ← hn r s hs, ← zpow_mul, ← zpow_mul,
      mul_comm]
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Kbar).injective
  have hK : (s₀ : Kbar) * r = s * r₀ := by exact_mod_cast hsr
  have hr' : (r : Kbar) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hr₀' : (r₀ : Kbar) ≠ 0 := Nat.cast_ne_zero.2 hr₀.ne'
  have hq : (s : Kbar) / r = s₀ / r₀ := by
    rw [div_eq_div_iff hr' hr₀']
    exact hK.symm
  rw [heq, galoisLogarithm_toFun_pow_div_zpow p log hx0, hq]
  field_simp
  ring

/-- Characterisation (`G`-equivariance): built on a `GaloisLogarithm`, the prolongation fixed by
a `G`-fixed `c` is `G`-equivariant, provided `G` acts isometrically on `K̄` (not assumed by the
setting; `s/r` in `log x + (s/r)(c − log p)` is read off `‖x‖`).
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_smul (log : GaloisLogarithm p Kbar G) (c : Kbar) (hc : ∀ g : G, g • c = c)
    (hiso : ∀ (g : G) (x : Kbar), ‖g • x‖ = ‖x‖) (g : G) (x : Kbar) :
    logExtension p log.toFun c (g • x) = g • logExtension p log.toFun c x := by
  have hσ : ∀ y : Kbar, g • y = MulSemiringAction.toRingHom G Kbar g y := fun _ ↦ rfl
  have hmap : ∀ (r : ℕ) (s : ℤ), (g • x) ^ r / (p : Kbar) ^ s = g • (x ^ r / (p : Kbar) ^ s) := by
    intro r s
    rw [hσ, hσ, map_div₀, map_pow, map_zpow₀, map_natCast]
  by_cases h : ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1
  · obtain ⟨r, hr, s, hs⟩ := h
    have hs' : ‖(g • x) ^ r / (p : Kbar) ^ s‖ = 1 := by rw [hmap, hiso, hs]
    rw [logExtension_galoisLogarithm_eq p log c _ r hr s hs',
      logExtension_galoisLogarithm_eq p log c _ r hr s hs, log.map_smul, hσ (_ + _), hσ,
      map_add, map_mul, map_sub, map_div₀, map_intCast, map_natCast, ← hσ c, hc,
      ← hσ (log.toFun p), ← log.map_smul, hσ (p : Kbar), map_natCast]
  · have h' : ¬∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖(g • x) ^ r / (p : Kbar) ^ s‖ = 1 := by
      rintro ⟨r, hr, s, hs⟩
      exact h ⟨r, hr, s, by rwa [hmap, hiso] at hs⟩
    rw [logExtension, dif_neg h', logExtension, dif_neg h, smul_zero]

/-- Characterisation (homomorphism `K̄^× → K̄`): built on a `GaloisLogarithm`, the prolongation
fixed by `c` is multiplicative on `K̄^×` when every `x ≠ 0` has `‖x‖^r = ‖p‖^s` for some `r > 0`
(value group in `|p|^ℚ`, as for the source's `K̄`).
Catalogue: nt-con-a-chosen-galois-equivariant-extension-of-log-to-k. -/
theorem logExtension_mul (log : GaloisLogarithm p Kbar G) (c : Kbar)
    (hval : ∀ x : Kbar, x ≠ 0 → ∃ r : ℕ, 0 < r ∧ ∃ s : ℤ, ‖x ^ r / (p : Kbar) ^ s‖ = 1)
    (x y : Kbar) (hx : x ≠ 0) (hy : y ≠ 0) :
    logExtension p log.toFun c (x * y) =
      logExtension p log.toFun c x + logExtension p log.toFun c y := by
  obtain ⟨r₁, hr₁, s₁, hs₁⟩ := hval x hx
  obtain ⟨r₂, hr₂, s₂, hs₂⟩ := hval y hy
  have hp0 := natCast_prime_ne_zero (Kbar := Kbar) p
  have hs : ‖(x * y) ^ (r₁ * r₂) / (p : Kbar) ^ (s₁ * r₂ + s₂ * r₁)‖ = 1 := by
    have he : (x * y) ^ (r₁ * r₂) / (p : Kbar) ^ (s₁ * r₂ + s₂ * r₁) =
        (x ^ r₁ / (p : Kbar) ^ s₁) ^ r₂ * (y ^ r₂ / (p : Kbar) ^ s₂) ^ r₁ := by
      rw [zpow_add₀ hp0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      ring
    rw [he, norm_mul, norm_pow, norm_pow, hs₁, hs₂, one_pow, one_pow, mul_one]
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Kbar).injective
  have hr₁' : (r₁ : Kbar) ≠ 0 := Nat.cast_ne_zero.2 hr₁.ne'
  have hr₂' : (r₂ : Kbar) ≠ 0 := Nat.cast_ne_zero.2 hr₂.ne'
  rw [logExtension_galoisLogarithm_eq p log c _ _ (Nat.mul_pos hr₁ hr₂) _ hs,
    logExtension_galoisLogarithm_eq p log c _ _ hr₁ _ hs₁,
    logExtension_galoisLogarithm_eq p log c _ _ hr₂ _ hs₂, log.map_mul _ _ hx hy]
  push_cast
  field_simp
  ring

/-- Degenerate: `log 1 = 0` for the `B_dR`-logarithm, in any topological `ℚ`-algebra.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLog_one {B : Type*} [CommRing B] [Algebra ℚ B] [TopologicalSpace B] :
    deRhamLog (1 : B) = 0 := by
  simp only [deRhamLog, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, mul_zero, tsum_zero]

/-- Agreement: `deRhamLog y` is Mathlib's series `PowerSeries.log` (`log(1 + X)`) summed at
`X = y - 1`, in any topological `ℚ`-algebra.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLog_eq_tsum_coeff_log {B : Type*} [CommRing B] [Algebra ℚ B] [TopologicalSpace B]
    (y : B) : deRhamLog y = ∑' n, PowerSeries.coeff n (PowerSeries.log B) * (y - 1) ^ n := by
  rw [deRhamLog, ← Nat.succ_injective.tsum_eq (f := fun n ↦
    PowerSeries.coeff n (PowerSeries.log B) * (y - 1) ^ n)]
  · refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_log, if_neg n.succ_ne_zero, Nat.cast_succ, pow_succ (-1 : ℚ) (n + 1),
      pow_succ (-1 : ℚ) n, mul_neg_one, mul_neg_one, neg_neg]
  · rintro (_ | n) hn
    · rw [Function.mem_support, PowerSeries.coeff_log, if_pos rfl, zero_mul] at hn
      exact absurd rfl hn
    · exact ⟨n, rfl⟩

/-- Agreement: on `ℝ` with its usual topology, the series is Mathlib's `Real.log` on `|y - 1| < 1`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLog_real (y : ℝ) (hy : |y - 1| < 1) : deRhamLog y = Real.log y := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - y) (by rwa [abs_sub_comm])).neg
  rw [sub_sub_cancel, neg_neg] at h
  rw [deRhamLog, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hm : (-1 : ℝ) ^ n * (-1) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  simp only [map_div₀, map_pow, map_neg, map_one, map_add, map_natCast]
  rw [show y - 1 = -(1 - y) by ring, neg_pow (1 - y), div_mul_eq_mul_div, ← mul_assoc, hm,
    neg_one_mul, neg_div]

variable {BdR : Type*} [Field BdR] [Algebra ℚ BdR] [TopologicalSpace BdR] {Bcris : Type*}
  [CommRing Bcris] [Algebra Bcris BdR] [Algebra Kbar BdR]

/-- Characterisation: Fontaine's formula extends `λ`: at `x = a ∈ R^×` (`b = 1`, `[1] = 1⁽⁰⁾ = 1`)
it is `λ(a)`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLambda_one (log : GaloisLogarithm p Kbar G) (a : Bcris) :
    deRhamLambda p log a (1 : BdR) 1 = algebraMap Bcris BdR a := by
  rw [deRhamLambda, map_one, div_one, deRhamLog_one, galoisLogarithm_toFun_one, map_zero, add_zero,
    add_zero]

/-- Characterisation: when `[b] = b⁽⁰⁾ ∈ K̄^×`, the formula gives `log(b⁽⁰⁾)`, the chosen logarithm.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLambda_algebraMap (log : GaloisLogarithm p Kbar G) (y : Kbar) (hy : y ≠ 0) :
    deRhamLambda p log (0 : Bcris) (algebraMap Kbar BdR y) y =
      algebraMap Kbar BdR (log.toFun y) := by
  rw [deRhamLambda, map_zero, zero_add, div_self ((_root_.map_ne_zero _).2 hy), deRhamLog_one,
    zero_add]

variable {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] [Algebra K₀ BdR]
  [IsScalarTower K₀ Bcris BdR]

/-- `ι⁺(log[p̃]) = log([p̃]/p) + log p`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem iotaPlus_X (Bplus : Subalgebra K₀ Bcris) (log : GaloisLogarithm p Kbar G) (tp : BdR) :
    Bst.iotaPlus p Bplus log tp X =
      deRhamLog (tp / (p : BdR)) + algebraMap Kbar BdR (log.toFun p) := by
  rw [Bst.iotaPlus, aevalTower_X, deRhamLambda, map_zero, zero_add, map_natCast]

/-- Characterisation: `ι⁺` is `B⁺_cris`-linear: `ι⁺(b) = b` for `b ∈ B⁺_cris`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem iotaPlus_C (Bplus : Subalgebra K₀ Bcris) (log : GaloisLogarithm p Kbar G) (tp : BdR)
    (b : Bplus) : Bst.iotaPlus p Bplus log tp (C b) = algebraMap Bcris BdR b := by
  rw [Bst.iotaPlus, aevalTower_C]
  rfl

/-- Agreement: `ι⁺` is the restriction to `B_t⁺ = B⁺_cris[u]` of `ι = ι_log : B_st → B_dR`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem iotaPlus_eq_logEmbedding [Algebra ℚ_[p] Bcris] (Bplus : Subalgebra K₀ Bcris)
    (log : GaloisLogarithm p Kbar G) (tp : BdR) :
    Bst.iotaPlus p Bplus log tp =
      ((Bst.logEmbedding p log (deRhamLog (tp / (p : BdR)))).restrictScalars K₀).comp
        (mapAlgHom Bplus.val) := by
  refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
  · simp only [Bst.iotaPlus, AlgHom.coe_comp, Function.comp_apply, CAlgHom_apply, aevalTower_C,
      IsScalarTower.coe_toAlgHom', Subalgebra.coe_val, Bst.logEmbedding,
      AlgHom.coe_restrictScalars', coe_mapAlgHom, map_C, RingHom.coe_coe, aeval_C]
  · simp only [Bst.iotaPlus, deRhamLambda, map_zero, map_natCast, zero_add, aevalTower_X,
      Bst.logEmbedding, AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom,
      Function.comp_apply, map_X, aeval_X]

variable [Algebra K BdR] [Algebra K₀ K] [IsScalarTower K₀ K BdR]

omit [Algebra ℚ BdR] [TopologicalSpace BdR] in
/-- Characterisation: `ι_K(1 ⊗ b) = ι(b)`.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
theorem iotaK_one_tmul (ι : Bst Bcris →ₐ[Bcris] BdR) (f : Bst Bcris) :
    Bst.iotaK (K := K) ι (1 ⊗ₜ[K₀] f) = ι f := by
  rw [Bst.iotaK, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.restrictScalars_apply]

omit [Algebra ℚ BdR] [TopologicalSpace BdR] in
/-- Characterisation: `ι_K` is `K`-linear: `ι_K(a ⊗ 1) = a`.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
theorem iotaK_tmul_one (ι : Bst Bcris →ₐ[Bcris] BdR) (a : K) :
    Bst.iotaK ι (a ⊗ₜ[K₀] (1 : Bst Bcris)) = algebraMap K BdR a := by
  rw [Bst.iotaK, Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.ofId_apply]

/-- Characterisation: `ῑ(1 ⊗ b) = ι⁺(b)`.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
theorem iotaBar_one_tmul (Bplus : Subalgebra K₀ Bcris) (log : GaloisLogarithm p Kbar G) (tp : BdR)
    (f : Bst Bplus) :
    Bst.iotaBar (K := K) p Bplus log tp (1 ⊗ₜ[K₀] f) = Bst.iotaPlus p Bplus log tp f := by
  rw [Bst.iotaBar, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Agreement: `ῑ` is `ι_K` (for `ι = ι_log`) on `K ⊗_{K₀} B_t⁺ → K ⊗_{K₀} B_st`.
Catalogue: nt-con-extension-of-to-b-st-and-to-k-scalar-extensions. -/
theorem iotaBar_eq_iotaK_comp [Algebra ℚ_[p] Bcris] (Bplus : Subalgebra K₀ Bcris)
    (log : GaloisLogarithm p Kbar G) (tp : BdR) :
    Bst.iotaBar (K := K) p Bplus log tp =
      (Bst.iotaK (Bst.logEmbedding p log (deRhamLog (tp / (p : BdR))))).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) (mapAlgHom Bplus.val)) := by
  refine Algebra.TensorProduct.ext' fun a f ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Bst.iotaBar, Bst.iotaK,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    AlgHom.restrictScalars_apply, iotaPlus_eq_logEmbedding]
  rfl

omit [Algebra ℚ BdR] [TopologicalSpace BdR] in
/-- The canonical embedding sends `u = log[p̃]` to `ℓ = log([p̃]/p)`.
Catalogue: nt-def-canonical-embedding-of-b-st-into-b-dr. -/
theorem canonicalEmbedding_X (ℓ : BdR) : Bst.canonicalEmbedding (Bcris := Bcris) ℓ X = ℓ := by
  rw [Bst.canonicalEmbedding, aeval_X]

omit [Algebra ℚ BdR] [TopologicalSpace BdR] in
/-- Agreement: `ι_log` is the canonical embedding when `log p = 0`.
Catalogue: nt-def-canonical-embedding-of-b-st-into-b-dr. -/
theorem logEmbedding_eq_canonicalEmbedding [Algebra ℚ_[p] Bcris] (log : GaloisLogarithm p Kbar G)
    (ℓ : BdR) (h : log.toFun p = 0) :
    Bst.logEmbedding p log ℓ = Bst.canonicalEmbedding (Bcris := Bcris) ℓ := by
  refine Polynomial.algHom_ext ?_
  rw [Bst.logEmbedding, Bst.canonicalEmbedding, aeval_X, aeval_X, h, map_zero, add_zero]

omit [Algebra ℚ BdR] [TopologicalSpace BdR] in
/-- Non-instance: `ι_log` is not the canonical embedding when `log p ≠ 0`.
Catalogue: nt-def-canonical-embedding-of-b-st-into-b-dr. -/
theorem logEmbedding_ne_canonicalEmbedding [Algebra ℚ_[p] Bcris] (log : GaloisLogarithm p Kbar G)
    (ℓ : BdR) (h : log.toFun p ≠ 0) :
    Bst.logEmbedding p log ℓ ≠ Bst.canonicalEmbedding (Bcris := Bcris) ℓ := by
  intro he
  have hX := DFunLike.congr_fun he X
  rw [Bst.logEmbedding, Bst.canonicalEmbedding, aeval_X, aeval_X] at hX
  exact h ((map_eq_zero _).1 (by linear_combination hX))

/-- Agreement: the canonical `N` is `N_v` for any `v` normalised by `v(p) = 1`.
Catalogue: nt-def-canonical-monodromy-operator. -/
theorem monodromy_eq_canonicalMonodromy [Algebra ℚ_[p] Bcris] (v : KbarValuation p Kbar)
    (hv : v.toAddValuation (p : Kbar) = 1) :
    Bst.monodromy p v = Bst.canonicalMonodromy (Bcris := Bcris) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [Bst.monodromy, Bst.canonicalMonodromy, hv, WithTop.untopD_one, Rat.cast_one, map_one]
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, neg_smul, one_smul]

/-- `N(log[p̃]) = −v₀(p) = −1`.
Catalogue: nt-def-canonical-monodromy-operator. -/
theorem canonicalMonodromy_X : Bst.canonicalMonodromy (X : Bst Bcris) = -1 := by
  rw [Bst.canonicalMonodromy, LinearMap.neg_apply, derivative_X]

/-- Characterisation: `N` kills `B_cris`.
Catalogue: nt-def-canonical-monodromy-operator. -/
theorem canonicalMonodromy_C (b : Bcris) : Bst.canonicalMonodromy (C b : Bst Bcris) = 0 := by
  rw [Bst.canonicalMonodromy, LinearMap.neg_apply, derivative_C, neg_zero]

section logTeichmuller

variable (O : Type*) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Agreement: on `B⁺_dR = BDeRhamPlus O p` with its natural topology, the series of `deRhamLog` at
the Teichmüller lift `[x]` of `x ∈ ℤ_p(1)*` sums to Canon's `log [x]`
(`BDeRhamPlus.logTeichmuller`): the `n`-th coordinate of the partial sums is constant once they
contain `0, …, n - 1`.
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem hasSum_deRhamLog_logTeichmuller
    [Algebra ℚ (Localization.Away (p : WittVector p (PreTilt O p)))]
    [Algebra ℚ (BDeRhamPlus O p)] (x : PreTilt.tateTwistUnits O p) :
    letI := BDeRhamPlus.naturalTopology O p
    HasSum (fun n : ℕ ↦ algebraMap ℚ (BDeRhamPlus O p) ((-1) ^ n / ((n : ℚ) + 1)) *
      (AdicCompletion.of _ _ (algebraMap (WittVector p (PreTilt O p))
        (Localization.Away (p : WittVector p (PreTilt O p)))
        (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p))) - 1) ^ (n + 1))
      (BDeRhamPlus.logTeichmuller O p x) := by
  let L := Localization.Away (p : WittVector p (PreTilt O p))
  let I := RingHom.ker (fontaineThetaInvertP O p)
  let u : L := algebraMap _ L (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1)
  let c : ℕ → L := fun k ↦ algebraMap ℚ L ((-1) ^ k / ((k : ℚ) + 1)) * u ^ (k + 1)
  have hu : u ∈ I := by
    have hx : PreTilt.untilt ((x : (PreTilt O p)ˣ) : PreTilt O p) = 1 := by
      simpa only [Units.coe_map, MonoidHom.coe_coe, Units.val_one] using
        congrArg Units.val ((MonoidHom.mem_ker).1 x.2)
    rw [RingHom.mem_ker, fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq,
      RingHom.comp_apply, map_sub, map_one, WittVector.fontaineTheta_teichmuller, hx, sub_self,
      map_zero]
  have hq : algebraMap ℚ (BDeRhamPlus O p) =
      (algebraMap L (AdicCompletion I L)).comp (algebraMap ℚ L) := Subsingleton.elim _ _
  have hterm : ∀ k : ℕ, @Eq (BDeRhamPlus O p)
      (algebraMap ℚ (BDeRhamPlus O p) ((-1) ^ k / ((k : ℚ) + 1)) *
        (AdicCompletion.of _ _ (algebraMap (WittVector p (PreTilt O p)) L
          (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p))) - 1) ^ (k + 1))
      (AdicCompletion.of I L (c k)) := by
    intro k
    rw [hq]
    change algebraMap L (AdicCompletion I L) (algebraMap ℚ L ((-1) ^ k / ((k : ℚ) + 1))) *
        (algebraMap L (AdicCompletion I L) (algebraMap (WittVector p (PreTilt O p)) L
          (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p))) - 1) ^ (k + 1) =
      algebraMap L (AdicCompletion I L) (algebraMap ℚ L ((-1) ^ k / ((k : ℚ) + 1)) *
        algebraMap (WittVector p (PreTilt O p)) L
          (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ (k + 1))
    rw [map_sub (algebraMap (WittVector p (PreTilt O p)) L), map_one, map_mul, map_pow, map_sub,
      map_one]
  have hval : ∀ n, (BDeRhamPlus.logTeichmuller O p x : AdicCompletion I L).val n =
      ∑ k ∈ Finset.range n, Submodule.mkQ (I ^ n • ⊤ : Submodule L L) (c k) := by
    intro n
    rw [← map_sum]
    rfl
  have hzero : ∀ n k, n ≤ k + 1 → Submodule.mkQ (I ^ n • ⊤ : Submodule L L) (c k) = 0 := by
    intro n k hnk
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hnk (Ideal.pow_mem_pow hu _))
  let τ : ∀ n : ℕ, TopologicalSpace (L ⧸ (I ^ n • ⊤ : Submodule L L)) := fun n ↦
    TopologicalSpace.coinduced (Submodule.mkQ (I ^ n • ⊤ : Submodule L L))
      (WittVector.invPTopology p (PreTilt.inverseLimitTopology O p))
  let _ : TopologicalSpace (AdicCompletion I L) :=
    TopologicalSpace.induced (fun x : AdicCompletion I L ↦ x.val) Pi.topologicalSpace
  have key : HasSum (fun k : ℕ ↦ AdicCompletion.of I L (c k))
      (show AdicCompletion I L from BDeRhamPlus.logTeichmuller O p x) := by
    change Filter.Tendsto _ Filter.atTop _
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Finset.range n)] with s hs
    rw [Function.comp_apply, AdicCompletion.val_sum_apply, hval, ← Finset.sum_subset hs]
    · rfl
    intro k _ hk
    exact hzero n k (by simp at hk; omega)
  have H : ∀ f : ℕ → BDeRhamPlus O p, (∀ k, f k = AdicCompletion.of I L (c k)) →
      letI := BDeRhamPlus.naturalTopology O p
      HasSum f (BDeRhamPlus.logTeichmuller O p x) := by
    intro f hf
    obtain rfl : f = _ := funext hf
    exact key
  exact H _ hterm

/-- Agreement: on `B⁺_dR = BDeRhamPlus O p` with its natural topology, `deRhamLog [x]` is Canon's
`log [x]` for `x ∈ ℤ_p(1)*`, provided the natural topology is Hausdorff (not proved in Canon; the
`tsum` is the limit of `hasSum_deRhamLog_logTeichmuller` only when limits are unique).
Catalogue: nt-con-the-map-dr-and-the-homomorphism-b-t-b-dr. -/
theorem deRhamLog_eq_logTeichmuller
    [Algebra ℚ (Localization.Away (p : WittVector p (PreTilt O p)))]
    [Algebra ℚ (BDeRhamPlus O p)] (hT2 : @T2Space _ (BDeRhamPlus.naturalTopology O p))
    (x : PreTilt.tateTwistUnits O p) :
    letI := BDeRhamPlus.naturalTopology O p
    deRhamLog (B := BDeRhamPlus O p) (AdicCompletion.of _ _ (algebraMap
        (WittVector p (PreTilt O p)) (Localization.Away (p : WittVector p (PreTilt O p)))
        (WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p)))) =
      BDeRhamPlus.logTeichmuller O p x := by
  let _ := BDeRhamPlus.naturalTopology O p
  exact (hasSum_deRhamLog_logTeichmuller p O x).tsum_eq

end logTeichmuller

end PAdicHodge

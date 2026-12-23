import Canon.NumberTheory.AbsoluteValue.Basic
import Canon.NumberTheory.Padics.PadicVal.Elementary
import Canon.RingTheory.Valuation.ValuedField
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Ostrowski

open Filter Topology

/-- The trivial valuation on `ℚ`: `v(x) = 0` for `x ≠ 0` and `v(0) = ∞`. -/
noncomputable def trivialAddValuationRat : AddValuation ℚ (WithTop ℝ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else 0) (by simp) (by simp)
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      rcases eq_or_ne (x + y) 0 with h | h <;> simp [hx, hy, h])
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      simp [hx, hy])

/-- The `p`-adic valuation `v_p` of `ℚ` with its values read in `ℝ ∪ {∞}` through `ℤ ⊆ ℝ`. -/
noncomputable def padicRealValuation (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℝ) :=
  (Rat.padicAddValuation p).map (Int.castAddHom ℝ).withTopMap rfl fun s t hst => by
    induction t using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      induction s using WithTop.recTopCoe with
      | top => exact absurd hst (by simp only [top_le_iff, WithTop.coe_ne_top,
          not_false_eq_true])
      | coe s => exact WithTop.coe_le_coe.2 (Int.cast_le.2 (WithTop.coe_le_coe.1 hst))

/-- The trivial absolute value on `ℚ` (`|x| = 1` for `x ≠ 0`) is an absolute value, and it
is nonarchimedean.
Catalogue: nt-def-absolute-value. -/
theorem absoluteValue_trivial_test :
    (∀ x : ℚ, x ≠ 0 → (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) x = 1) ∧
      IsNonarchimedean ⇑(AbsoluteValue.trivial : AbsoluteValue ℚ ℝ) := by
  refine ⟨fun x hx => AbsoluteValue.trivial_apply hx, fun a b => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne (a + b) 0 with hab | hab
  · simp [hab, ha]
  · simp [ha, hb, hab]

/-- `|p|_p = 1/p`, `|1|_p = 1`, `|p^n|_p = 1/p^n` and `|p^n|_p → 0` as `n → ∞`.
Catalogue: nt-def-p-adic-absolute-value. -/
theorem padic_test (p : ℕ) [hp : Fact p.Prime] :
    Rat.AbsoluteValue.padic p p = (p : ℝ)⁻¹ ∧ Rat.AbsoluteValue.padic p 1 = 1 ∧
      (∀ n : ℕ, Rat.AbsoluteValue.padic p ((p : ℚ) ^ n) = ((p : ℝ) ^ n)⁻¹) ∧
      Tendsto (fun n : ℕ => Rat.AbsoluteValue.padic p ((p : ℚ) ^ n)) atTop (𝓝 0) := by
  have h1 : Rat.AbsoluteValue.padic p p = (p : ℝ)⁻¹ := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime, Rat.cast_inv,
      Rat.cast_natCast]
  have hpow : ∀ n : ℕ, Rat.AbsoluteValue.padic p ((p : ℚ) ^ n) = ((p : ℝ) ^ n)⁻¹ := fun n => by
    rw [AbsoluteValue.map_pow, h1, inv_pow]
  refine ⟨h1, by simp, hpow, ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simp_rw [hpow, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by positivity))
    (inv_lt_one_of_one_lt₀ hp1)

/-- `v_p(p) = 1` and `v_p(q) = 0` for every prime `q ≠ p`.
Catalogue: nt-def-p-adic-valuation-3. -/
theorem padicAddValuation_test (p : ℕ) [hp : Fact p.Prime] :
    Rat.padicAddValuation p p = 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p → Rat.padicAddValuation p q = 0 := by
  have hv : ∀ x : ℚ, x ≠ 0 → Rat.padicAddValuation p x = (padicValRat p x : WithTop ℤ) :=
    fun x hx => by simp only [Rat.padicAddValuation, AddValuation.of_apply, hx, ↓reduceIte]
  refine ⟨?_, fun q hq hqp => ?_⟩
  · rw [hv _ (by exact_mod_cast hp.out.ne_zero), padicValRat.self hp.out.one_lt, WithTop.coe_one]
  · rw [hv _ (by exact_mod_cast hq.ne_zero), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd
        (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 h).symm),
      Nat.cast_zero, WithTop.coe_zero]

/-- Negative values: `v_p(p^k) = k` for every integer `k`, so `v_p(1/p) = -1`.
Catalogue: nt-def-p-adic-valuation-3. -/
theorem padicAddValuation_zpow (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    Rat.padicAddValuation p ((p : ℚ) ^ k) = k := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [Rat.padicAddValuation, AddValuation.of_apply, zpow_ne_zero k hp0, ↓reduceIte,
    padicValRat.zpow, padicValRat.self hp.out.one_lt, mul_one]

/-- Agreement with the integers: `v_p(n) = ν_p(n)` for `n ∈ ℤ`, where `ν_p = epadicValInt p` of
`Canon.NumberTheory.Padics.PadicVal.Elementary` (both are `∞` at `0`).
Catalogue: nt-def-p-adic-valuation-3. -/
theorem padicAddValuation_intCast (p : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    Rat.padicAddValuation p n = (epadicValInt p n).map (Nat.cast : ℕ → ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Int.cast_zero, AddValuation.map_zero, epadicValInt, emultiplicity_zero, ENat.map_top]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have he : epadicValInt p n = (padicValInt p n : ℕ∞) := by
    rw [epadicValInt, padicValInt,
      padicValNat_eq_emultiplicity_of_ne_one hp.out.one_lt.ne' (Int.natAbs_ne_zero.2 hn),
      Int.emultiplicity_natAbs]
  simp only [Rat.padicAddValuation, AddValuation.of_apply, hn', ↓reduceIte, he,
    ENat.map_natCast, padicValRat.of_int]

/-- Degenerate case: the trivial valuation has value group `0`.
Catalogue: nt-def-value-group. -/
theorem valueGroup_trivial : trivialAddValuationRat.valueGroup = ⊥ := by
  ext r
  rw [AddSubgroup.mem_bot]
  constructor
  · rintro ⟨x, hx, hxr⟩
    simp only [trivialAddValuationRat, AddValuation.of_apply, hx, ↓reduceIte] at hxr
    exact_mod_cast hxr.symm
  · rintro rfl
    exact zero_mem _

/-- The value group of `v_p` (read in `ℝ`) is `ℤ ⊆ ℝ`: the image `v_p(ℚ^×)`, not all of `ℝ`.
Catalogue: nt-def-value-group. -/
theorem valueGroup_padicRealValuation (p : ℕ) [hp : Fact p.Prime] :
    (padicRealValuation p).valueGroup = AddSubgroup.zmultiples 1 := by
  have hv : ∀ x : ℚ, x ≠ 0 → padicRealValuation p x = ((padicValRat p x : ℝ) : WithTop ℝ) := by
    intro x hx
    have hq : Rat.padicAddValuation p x = (padicValRat p x : WithTop ℤ) := by
      simp only [Rat.padicAddValuation, AddValuation.of_apply, hx, ↓reduceIte]
    exact (congrArg (Int.castAddHom ℝ).withTopMap hq).trans rfl
  ext r
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨x, hx, hxr⟩
    rw [hv x hx] at hxr
    exact ⟨padicValRat p x, by rw [zsmul_one]; exact_mod_cast hxr⟩
  · rintro ⟨k, rfl⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    refine ⟨(p : ℚ) ^ k, zpow_ne_zero k hp0, ?_⟩
    rw [hv _ (zpow_ne_zero k hp0), padicValRat.zpow, padicValRat.self hp.out.one_lt, mul_one,
      zsmul_one]

/-- Agreement: the absolute value `(1/p)^{v_p(x)}` of `v_p` with `c = 1/p` is Mathlib's `p`-adic
absolute value `|x|_p`.
Catalogue: nt-def-absolute-value-associated-to-a-valuation. -/
theorem toAbsoluteValue_padic (p : ℕ) [hp : Fact p.Prime] (x : ℚ) :
    (padicRealValuation p).toAbsoluteValue (p : ℝ)⁻¹ (inv_pos.2 (by exact_mod_cast hp.out.pos))
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) x =
      Rat.AbsoluteValue.padic p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hv : padicRealValuation p x = ((padicValRat p x : ℝ) : WithTop ℝ) := by
    have hq : Rat.padicAddValuation p x = (padicValRat p x : WithTop ℤ) := by
      simp only [Rat.padicAddValuation, AddValuation.of_apply, hx, ↓reduceIte]
    exact (congrArg (Int.castAddHom ℝ).withTopMap hq).trans rfl
  have hp0 : (0 : ℝ) ≤ p := by positivity
  change (if h : padicRealValuation p x = ⊤ then 0
    else ((p : ℝ)⁻¹) ^ (padicRealValuation p x).untop h) = _
  simp only [hv, WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe,
    Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx, Real.inv_rpow hp0,
    Real.rpow_intCast, Rat.cast_inv, Rat.cast_zpow, Rat.cast_natCast, zpow_neg]

/-- An element of valuation `1` (a uniformiser of a normalised valuation) has absolute value `c`.
Catalogue: nt-def-absolute-value-associated-to-a-valuation. -/
theorem toAbsoluteValue_of_eq_one {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) (c : ℝ)
    (hc₀ : 0 < c) (hc₁ : c < 1) {x : K} (hx : v x = 1) : v.toAbsoluteValue c hc₀ hc₁ x = c := by
  change (if h : v x = ⊤ then 0 else c ^ (v x).untop h) = c
  simp only [hx, WithTop.one_ne_top, ↓reduceDIte, WithTop.untop_one, Real.rpow_one]

/-- The absolute value `c^{v(·)}` attached to a valuation is nonarchimedean.
Catalogue: nt-def-absolute-value-associated-to-a-valuation. -/
theorem toAbsoluteValue_isNonarchimedean {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) : IsNonarchimedean ⇑(v.toAbsoluteValue c hc₀ hc₁) := by
  intro x y
  change (if h : v (x + y) = ⊤ then 0 else c ^ (v (x + y)).untop h) ≤
    max (if h : v x = ⊤ then 0 else c ^ (v x).untop h)
      (if h : v y = ⊤ then 0 else c ^ (v y).untop h)
  have anti : ∀ s t : WithTop ℝ, s ≤ t →
      (if h : t = ⊤ then (0 : ℝ) else c ^ t.untop h) ≤
        (if h : s = ⊤ then (0 : ℝ) else c ^ s.untop h) := by
    intro s t hst
    induction t using WithTop.recTopCoe with
    | top =>
      simp only [↓reduceDIte]
      split_ifs
      exacts [le_rfl, (Real.rpow_pos_of_pos hc₀ _).le]
    | coe t =>
      induction s using WithTop.recTopCoe with
      | top => exact absurd hst (by simp only [top_le_iff, WithTop.coe_ne_top,
          not_false_eq_true])
      | coe s =>
        simp only [WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
        exact Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le (WithTop.coe_le_coe.1 hst)
  have hadd := v.map_add x y
  rcases le_total (v x) (v y) with h | h
  · rw [min_eq_left h] at hadd
    exact (anti _ _ hadd).trans (le_max_left _ _)
  · rw [min_eq_right h] at hadd
    exact (anti _ _ hadd).trans (le_max_right _ _)

/-- Degenerate case: the absolute value attached to the trivial valuation is the trivial absolute
value, for every `0 < c < 1`.
Catalogue: nt-def-absolute-value-associated-to-a-valuation. -/
theorem toAbsoluteValue_trivial (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    trivialAddValuationRat.toAbsoluteValue c hc₀ hc₁ = AbsoluteValue.trivial := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AbsoluteValue.map_zero, AbsoluteValue.map_zero]
  rw [AbsoluteValue.trivial_apply hx]
  change (if h : trivialAddValuationRat x = ⊤ then 0
    else c ^ (trivialAddValuationRat x).untop h) = 1
  have hv : trivialAddValuationRat x = 0 := by
    simp only [trivialAddValuationRat, AddValuation.of_apply, hx, ↓reduceIte]
  simp only [hv, WithTop.zero_ne_top, ↓reduceDIte, WithTop.untop_zero, Real.rpow_zero]

/-- `1/2` lies in the valuation ring `{v_3 ≥ 0} = ℤ_(3)` of `v_3` and `1/3` does not.
Catalogue: nt-def-valuation-ring-of-a-valued-field. -/
theorem valuationSubring_padic_three :
    (1 / 2 : ℚ) ∈ (Rat.padicAddValuation 3).valuationSubring ∧
      (1 / 3 : ℚ) ∉ (Rat.padicAddValuation 3).valuationSubring := by
  have hv : ∀ x : ℚ, x ≠ 0 → Rat.padicAddValuation 3 x = (padicValRat 3 x : WithTop ℤ) :=
    fun x hx => by simp only [Rat.padicAddValuation, AddValuation.of_apply, hx, ↓reduceIte]
  have h2 : padicValRat 3 (1 / 2) = 0 := by
    have h := padicValRat.of_nat (p := 3) (n := 2)
    rw [Nat.cast_ofNat] at h
    rw [one_div, padicValRat.inv, neg_eq_zero, h,
      padicValNat.eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  have h3 : padicValRat 3 (1 / 3) = -1 := by
    have h := padicValRat.self (p := 3) (by norm_num)
    rw [Nat.cast_ofNat] at h
    rw [one_div, padicValRat.inv, h]
  constructor
  · change (0 : WithTop ℤ) ≤ Rat.padicAddValuation 3 (1 / 2)
    have h : Rat.padicAddValuation 3 (1 / 2) = 0 := by
      rw [hv _ (by norm_num), h2, WithTop.coe_zero]
    exact h.symm.le
  · intro hmem
    change (0 : WithTop ℤ) ≤ Rat.padicAddValuation 3 (1 / 3) at hmem
    rw [hv _ (by norm_num), h3, ← WithTop.coe_zero, WithTop.coe_le_coe] at hmem
    omega

/-- Agreement with `Canon.RingTheory.Valuation.ValuedField`: for a valuation field `F = (K, v)` the
ring `{v ≥ 0}` is the valuation subring `{|x| ≤ 1}` of `|·| = e^{-v}` used there as `O_K`.
Catalogue: nt-def-valuation-ring-of-a-valued-field. -/
theorem valuationSubring_eq_expNeg {K : Type*} [Field K] (F : ValuationField K) :
    F.v.valuationSubring = F.v.expNeg.valuationSubring := by
  ext x
  change 0 ≤ F.v x ↔ F.v.expNeg x ≤ 1
  rw [AddValuation.expNeg_apply]
  generalize F.v x = s
  induction s using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    simp only [WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe, Real.toNNReal_le_one,
      Real.exp_le_one_iff, neg_nonpos]

/-- Degenerate case: the valuation ring of the trivial valuation is the whole field.
Catalogue: nt-def-valuation-ring-of-a-valued-field. -/
theorem valuationSubring_trivial : trivialAddValuationRat.valuationSubring = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  change (0 : WithTop ℝ) ≤ trivialAddValuationRat x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AddValuation.map_zero]
    exact le_top
  · simp only [trivialAddValuationRat, AddValuation.of_apply, hx, ↓reduceIte, le_refl]

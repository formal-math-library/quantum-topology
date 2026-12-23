import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.VacuumRow

/-!
# Modular invariants with the pair `{1, n - 1}` in the row of the vacuum

Such a modular invariant of level `k = n - 2` lives on odd shifted labels and is unchanged by
reflecting either label; it is the extension of type `D` or, at `n = 18`, of type `E₇`.

## Main results

* `SharedLemmas.SlTwo.eq_dSeriesMatrix_or_eq_exceptionalE7_of_pair`
-/

open Finset hiding fold
open Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

/-- The two hypotheses on the row of the vacuum of an extension of type `D`. -/
structure HasPairRow {k : ℕ} (n : ℕ) (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Prop where
  /-- The level is `n ≡ 2 (mod 4)` and at least six. -/
  level : n % 4 = 2 ∧ 2 < n
  /-- The reflected vacuum occurs once. -/
  last : mult Z 1 (n - 1) = 1
  /-- No other label occurs. -/
  zero : ∀ b, 1 < b → b + 1 < n → mult Z 1 b = 0

variable {k n : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

/-- The pattern passes to the transpose. -/
theorem hasPairRow_transpose (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (h : HasPairRow n Z) :
    HasPairRow n Zᵀ where
  level := h.level
  last := by
    have := h.level
    rw [mult_transpose, apply_one_eq hZ hk (by omega) (by omega)]; exact h.last
  zero b hb₀ hb := by
    rw [mult_transpose, apply_one_eq hZ hk (by omega) (by omega)]; exact h.zero b hb₀ hb

/-- The column sums: twice the eigenvector on odd labels, zero on even ones. -/
theorem vecMul_sn_of_pair (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (h : HasPairRow n Z)
    {b : ℕ} (hb₀ : 0 < b) (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n c * mult Z c b = if b % 2 = 1 then 2 * sn n b else 0 := by
  obtain ⟨hn4, hn⟩ := h.level
  rw [vecMul_sn_eq hZ hk {1, n - 1} (by
      intro c hc; simp only [mem_insert, mem_singleton] at hc; simp only [mem_Ioo]; omega)
    (fun c hc hc' => by
      simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
      exact h.zero c (by omega) (by omega)) hb₀ hb, sum_pair (by omega),
    sn_sub_mul (show 1 ≤ n by omega) b, mult_one_one hZ, h.last]
  rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
  · rw [if_neg (by omega), (show Odd (b + 1) from Nat.odd_iff.2 (by omega)).neg_one_pow]
    simp
  · rw [if_pos hb2, (show Even (b + 1) from Nat.even_iff.2 (by omega)).neg_one_pow]
    simp; ring

/-- Even columns vanish. -/
theorem column_eq_zero_of_pair (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (h : HasPairRow n Z)
    {b c : ℕ} (hb₀ : 0 < b) (hb : b < n) (hb2 : b % 2 = 0) (hc₀ : 0 < c) (hc : c < n) :
    mult Z c b = 0 :=
  column_eq_zero hZ (by rw [vecMul_sn_of_pair hZ hk h hb₀ hb, if_neg (by omega)]) hc₀ hc

/-- Every row is symmetric under the reflection of the label. -/
theorem apply_sub_eq (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (h : HasPairRow n Z) {a e : ℕ}
    (ha₀ : 0 < a) (ha : a < n) (he₀ : 0 < e) (he : e < n) : mult Z a (n - e) = mult Z a e := by
  have hinv : ∀ e, 0 < e → e < n →
      ∑ b ∈ Ioo 0 n, (∑ c ∈ Ioo 0 n, (mult Z a c : ℝ) * sn n ((c : ℤ) * b)) * sn n ((e : ℤ) * b) =
        mult Z a e * ((n : ℝ) / 2) := by
    intro e he₀ he
    simp only [sum_mul, mul_assoc (mult Z _ _ : ℝ)]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_eq_single e]
    · rw [sum_sn_mul_sn he₀ he he₀ he, if_pos rfl]
    · intro c hc hce
      rw [mem_Ioo] at hc
      rw [sum_sn_mul_sn hc.1 hc.2 he₀ he, if_neg hce, mul_zero]
    · intro h'; exact absurd (mem_Ioo.2 ⟨he₀, he⟩) h'
  have h1 := hinv (n - e) (by omega) (by omega)
  rw [sum_congr rfl fun b hb => ?_, hinv e he₀ he] at h1
  · have hn : (n : ℝ) / 2 ≠ 0 := by
      have := h.level; have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    exact_mod_cast (mul_right_cancel₀ hn h1).symm
  rw [mem_Ioo] at hb
  rw [sn_sub_mul he.le b]
  rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
  · rw [← sum_sn_mul_mult hZ hk a b ha₀ ha hb.1 hb.2, sum_eq_zero fun c hc => by
      simp [column_eq_zero_of_pair hZ hk h hb.1 hb.2 hb2 (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2]]
    simp
  · rw [(show Even (b + 1) from Nat.even_iff.2 (by omega)).neg_one_pow, one_mul]

/-- An odd column other than the middle one is the pair `{a, n - a}` or the middle label. -/
theorem column_cases_of_pair (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (h : HasPairRow n Z)
    {a : ℕ} (ha : a < n) (ha2 : a % 2 = 1) (ham : 2 * a ≠ n) :
    (∀ d, 0 < d → d < n → mult Z d a = (if d = a then 1 else 0) + (if d + a = n then 1 else 0)) ∨
      (sn n a = 1 / 2 ∧ ∀ d, 0 < d → d < n → mult Z d a = if 2 * d = n then 1 else 0) := by
  obtain ⟨hn4, hn⟩ := h.level
  have ha₀ : 0 < a := by omega
  have hua := sn_pos ha₀ ha
  have hrowsum : ∀ d, 0 < d → d < n →
      ∑ e ∈ Ioo 0 n, sn n e * mult Z d e = if d % 2 = 1 then 2 * sn n d else 0 :=
    fun d => vecMul_sn_of_pair (isModularInvariant_transpose hZ) hk (hasPairRow_transpose hZ hk h)
  have hcolsum := vecMul_sn_of_pair hZ hk h ha₀ ha
  rw [if_pos ha2] at hcolsum
  have hq : ∑ d ∈ Ioo 0 n, mult Z d a * mult Z d a ≤ 2 := by
    have : (∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * mult Z d a) * (2 * sn n a) ≤ 2 * (2 * sn n a) := by
      calc _ ≤ ∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * ∑ e ∈ Ioo 0 n, sn n e * mult Z d e := by
            rw [sum_mul]
            refine sum_le_sum fun d hd => ?_
            rw [mem_Ioo] at hd
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast mult_nonneg hZ d a)
            refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
              (show {a, n - a} ⊆ Ioo 0 n by
                intro e he; simp only [mem_insert, mem_singleton] at he
                simp only [mem_Ioo]; omega)
              fun e he _ => mul_nonneg (sn_pos (mem_Ioo.1 he).1 (mem_Ioo.1 he).2).le
                (by exact_mod_cast mult_nonneg hZ d e))
            rw [sum_pair (by omega), apply_sub_eq hZ hk h hd.1 hd.2 ha₀ ha,
              Nat.cast_sub ha.le, sn_self_sub (by omega)]
            ring
        _ ≤ ∑ d ∈ Ioo 0 n, 2 * (sn n d * mult Z d a) := by
            refine sum_le_sum fun d hd => ?_
            rw [mem_Ioo] at hd
            have h0 : (0 : ℝ) ≤ mult Z d a := by exact_mod_cast mult_nonneg hZ d a
            rw [hrowsum d hd.1 hd.2]
            split_ifs
            · linarith
            · have := mul_nonneg (sn_pos hd.1 hd.2).le h0
              linarith
        _ = 2 * (2 * sn n a) := by rw [← mul_sum, hcolsum]
    have h' : (∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * mult Z d a) ≤ 2 :=
      le_of_mul_le_mul_right this (by linarith)
    exact_mod_cast h'
  have hone : ∀ d ∈ Ioo 0 n, mult Z d a ≠ 0 → mult Z d a = 1 := fun d hd hd0 => by
    have := single_le_sum (f := fun e : ℕ => mult Z e a * mult Z e a)
      (fun e _ => mul_self_nonneg _) hd
    have := mult_nonneg hZ d a
    nlinarith [show 1 ≤ mult Z d a by omega]
  by_cases hc : ∃ c ∈ Ioo 0 n, 2 * c ≠ n ∧ mult Z c a ≠ 0
  · obtain ⟨c, hc, hcm, hcne⟩ := hc
    obtain ⟨hc₀, hcn⟩ := mem_Ioo.1 hc
    have hc' : mult Z (n - c) a = mult Z c a :=
      apply_sub_eq (isModularInvariant_transpose hZ) hk (hasPairRow_transpose hZ hk h) ha₀ ha
        hc₀ hcn
    have hmem : n - c ∈ Ioo 0 n := mem_Ioo.2 ⟨by omega, by omega⟩
    have hrest : ∀ d ∈ Ioo 0 n, d ≠ c → d ≠ n - c → mult Z d a = 0 := by
      intro d hd h1 h2
      by_contra hd0
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ => mult Z e a * mult Z e a)
        (show {d, c, n - c} ⊆ Ioo 0 n by simp [insert_subset_iff, hd, hc, hmem])
        (fun e _ _ => mul_self_nonneg _)
      rw [sum_insert (by simp [h1, h2]), sum_pair (by omega), hc', hone d hd hd0,
        hone c hc hcne] at hle
      omega
    have heq : sn n c = sn n a := by
      rw [← sum_subset (show {c, n - c} ⊆ Ioo 0 n by simp [insert_subset_iff, hc, hmem])
        (fun d hd hd' => by
          simp only [mem_insert, mem_singleton, not_or] at hd'
          simp [hrest d hd hd'.1 hd'.2]),
        sum_pair (by omega), hc', hone c hc hcne, Nat.cast_sub hcn.le,
        sn_self_sub (by omega)] at hcolsum
      push_cast at hcolsum; linarith
    left
    intro d hd₀ hd
    have hd' : d ∈ Ioo 0 n := mem_Ioo.2 ⟨hd₀, hd⟩
    rcases eq_or_eq_of_sn_eq hcn ha heq with hca | hca
    · subst hca
      by_cases h1 : d = c
      · subst h1; rw [hone d hd' hcne, if_pos rfl, if_neg (by omega), add_zero]
      · by_cases h2 : d = n - c
        · subst h2; rw [hc', hone c hc hcne, if_neg h1, if_pos (by omega), zero_add]
        · rw [hrest d hd' h1 h2, if_neg h1, if_neg (by omega), add_zero]
    · by_cases h1 : d = c
      · subst h1; rw [hone d hd' hcne, if_neg (by omega), if_pos hca, zero_add]
      · by_cases h2 : d = n - c
        · rw [h2, hc', hone c hc hcne, if_pos (by omega), if_neg (by omega), add_zero]
        · rw [hrest d hd' h1 h2, if_neg (by omega), if_neg (by omega), add_zero]
  · push Not at hc
    obtain ⟨m, hm⟩ : ∃ m, 2 * m = n := ⟨n / 2, by omega⟩
    have hmI : m ∈ Ioo 0 n := mem_Ioo.2 ⟨by omega, by omega⟩
    rw [sum_eq_single m (fun d hd hdm => by simp [hc d hd (by omega)]) (absurd hmI)] at hcolsum
    have hsm : sn n m = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      subst hm
      unfold sn
      rw [show Real.pi * ((m : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
        push_cast; field_simp]
      exact Real.sin_pi_div_two
    have hne : mult Z m a ≠ 0 := by
      intro h0; rw [h0] at hcolsum; simp at hcolsum; linarith
    rw [hone m hmI hne, hsm] at hcolsum
    push_cast at hcolsum
    refine .inr ⟨by linarith, fun d hd₀ hd => ?_⟩
    split_ifs with hdm
    · obtain rfl : d = m := by omega
      exact hone d hmI hne
    · exact hc d (mem_Ioo.2 ⟨hd₀, hd⟩) hdm

/-- The matrix of type `D` at levels divisible by four, recognised by its multiplicities. -/
theorem eq_dSeriesMatrix_of_mult (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (hn4 : n % 4 = 2)
    (h : ∀ a b, 0 < a → a < n → 0 < b → b < n → mult Z a b = if a % 2 = 1 ∧ b % 2 = 1 then
      (if a = b then 1 else 0) + (if a + b = n then 1 else 0) else 0) :
    Z = dSeriesMatrix k := by
  ext a b
  rw [← cast_mult hZ, h (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega),
    dSeriesMatrix, Matrix.of_apply, if_pos (show 4 ∣ k by omega)]
  push_cast
  refine if_congr (by rw [Nat.even_iff, Nat.even_iff]; omega) ?_ rfl
  exact congrArg₂ (· + ·) (if_congr (by rw [Fin.ext_iff]) rfl rfl)
    (if_congr (by omega) rfl rfl)

/-- A modular invariant with the pair `{1, n - 1}` in the vacuum row is of type `D` or `E₇`. -/
theorem eq_dSeriesMatrix_or_eq_exceptionalE7_of_pair (hZ : IsModularInvariant k Z) (hk : k + 2 = n)
    (h : HasPairRow n Z) :
    Z = dSeriesMatrix k ∨ ∃ h : k = 16, Z = exceptionalE7.submatrix
      (Fin.cast (congrArg (· + 1) h)) (Fin.cast (congrArg (· + 1) h)) := by
  obtain ⟨hn4, hn⟩ := h.level
  have ht := hasPairRow_transpose hZ hk h
  obtain ⟨m, hm⟩ : ∃ m, 2 * m = n := ⟨n / 2, by omega⟩
  have hmI : m ∈ Ioo 0 n := mem_Ioo.2 ⟨by omega, by omega⟩
  have hrow0 : ∀ a b, 0 < a → a < n → a % 2 = 0 → 0 < b → b < n → mult Z a b = 0 :=
    fun a b ha₀ ha ha2 hb₀ hb =>
      column_eq_zero_of_pair (isModularInvariant_transpose hZ) hk ht ha₀ ha ha2 hb₀ hb
  have hsum_m := vecMul_sn_of_pair hZ hk h (mem_Ioo.1 hmI).1 (mem_Ioo.1 hmI).2
  rw [if_pos (show m % 2 = 1 by omega)] at hsum_m
  have hsm : sn n m = 1 := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    subst hm
    unfold sn
    rw [show Real.pi * ((m : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
      push_cast; field_simp]
    exact Real.sin_pi_div_two
  rw [hsm] at hsum_m
  -- the middle column, away from the middle row
  have hmid : ∀ d, d < n → d % 2 = 1 → 2 * d ≠ n →
      mult Z d m = if mult Z d d = 0 then 1 else 0 := by
    intro d hd hd2 hdm
    rcases column_cases_of_pair (isModularInvariant_transpose hZ) hk ht hd hd2 hdm with h1 | ⟨-, h1⟩
    · have e1 : mult Z d d = _ := h1 d (by omega) hd
      have e2 : mult Z d m = _ := h1 m (mem_Ioo.1 hmI).1 (mem_Ioo.1 hmI).2
      rw [if_pos rfl, if_neg (show ¬ d + d = n by omega)] at e1
      rw [if_neg (show ¬ m = d by omega), if_neg (show ¬ m + d = n by omega)] at e2
      rw [e2, if_neg (by omega)]; rfl
    · have e1 : mult Z d d = _ := h1 d (by omega) hd
      have e2 : mult Z d m = _ := h1 m (mem_Ioo.1 hmI).1 (mem_Ioo.1 hmI).2
      rw [if_neg hdm] at e1
      rw [if_pos hm] at e2
      rw [e2, if_pos e1]
  by_cases hall : ∀ a, a < n → a % 2 = 1 → 2 * a ≠ n → mult Z a a ≠ 0
  · left
    have hcol : ∀ a, a < n → a % 2 = 1 → 2 * a ≠ n → ∀ d, 0 < d → d < n →
        mult Z d a = (if d = a then 1 else 0) + (if d + a = n then 1 else 0) := by
      intro a ha ha2 ham
      rcases column_cases_of_pair hZ hk h ha ha2 ham with h1 | ⟨-, h1⟩
      · exact h1
      · exact absurd (by rw [h1 a (by omega) ha, if_neg ham]) (hall a ha ha2 ham)
    refine eq_dSeriesMatrix_of_mult hZ hk hn4 fun a b ha₀ ha hb₀ hb => ?_
    by_cases hb2 : b % 2 = 1
    swap
    · rw [column_eq_zero_of_pair hZ hk h hb₀ hb (by omega) ha₀ ha, if_neg (by omega)]
    by_cases ha2 : a % 2 = 1
    swap
    · rw [hrow0 a b ha₀ ha (by omega) hb₀ hb, if_neg (by omega)]
    rw [if_pos ⟨ha2, hb2⟩]
    by_cases hbm : 2 * b = n
    swap
    · exact hcol b hb hb2 hbm a ha₀ ha
    obtain rfl : b = m := by omega
    by_cases ham : a = b
    · subst ham
      rw [sum_eq_single a (fun d hd hdm => ?_) (absurd hmI), hsm] at hsum_m
      · rw [if_pos rfl, if_pos (by omega)]
        have h1 : (mult Z a a : ℝ) = 2 := by linarith
        exact_mod_cast h1
      · obtain ⟨hd₀, hd⟩ := mem_Ioo.1 hd
        rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
        · simp [hrow0 d a hd₀ hd hd2 hb₀ hb]
        · simp [hmid d hd hd2 (by omega), if_neg (hall d hd hd2 (by omega))]
    · rw [hmid a ha ha2 (by omega), if_neg (hall a ha ha2 (by omega)), if_neg ham,
        if_neg (by omega)]; rfl
  right
  push Not at hall
  obtain ⟨a₀, ha₀n, ha₀2, ha₀m, ha₀z⟩ := hall
  have hhalf : ∀ a, a < n → sn n a = 1 / 2 → 6 * a = n ∨ 6 * a = 5 * n := by
    intro a ha h2
    have e : sn (6 * n) ((6 * a : ℕ) : ℤ) = sn (6 * n) (n : ℤ) := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      unfold sn at h2 ⊢
      rw [show Real.pi * (((6 * a : ℕ) : ℤ) : ℝ) / ((6 * n : ℕ) : ℝ) =
          Real.pi * ((a : ℤ) : ℝ) / n by push_cast; field_simp,
        show Real.pi * ((n : ℤ) : ℝ) / ((6 * n : ℕ) : ℝ) = Real.pi / 6 by push_cast; field_simp,
        Real.sin_pi_div_six]
      exact h2
    rcases eq_or_eq_of_sn_eq (n := 6 * n) (by omega) (by omega) e with h | h <;> omega
  have hspec : ∀ a, a < n → a % 2 = 1 → 2 * a ≠ n → mult Z a a = 0 →
      (6 * a = n ∨ 6 * a = 5 * n) ∧ ∀ d, 0 < d → d < n →
        mult Z d a = if 2 * d = n then 1 else 0 := by
    intro a ha ha2 ham hz
    rcases column_cases_of_pair hZ hk h ha ha2 ham with h1 | ⟨h2, h1⟩
    · have := h1 a (by omega) ha
      rw [hz, if_pos rfl, if_neg (by omega)] at this; omega
    · exact ⟨hhalf a ha h2, h1⟩
  obtain ⟨h6, hcol0⟩ := hspec a₀ ha₀n ha₀2 ha₀m ha₀z
  obtain ⟨q, rfl⟩ : ∃ q, n = 6 * q := ⟨n / 6, by omega⟩
  have hmq : m = 3 * q := by omega
  subst hmq
  have hZq : mult Z (3 * q) q = 1 := by
    have e := hcol0 (3 * q) (by omega) (by omega)
    rw [if_pos hm] at e
    rcases h6 with h6 | h6
    · rw [show a₀ = q by omega] at e; exact e
    · have := apply_sub_eq hZ hk h (show 0 < 3 * q by omega) (show 3 * q < 6 * q by omega)
        (show 0 < q by omega) (show q < 6 * q by omega)
      rw [show 6 * q - q = a₀ by omega] at this
      omega
  have hq3 : 3 ∣ q := by
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 (mult_sq_modEq hZ hk (3 * q) q (by omega) (by omega)
      (by omega) (by omega) (by rw [hZq]; norm_num))
    push_cast at ht
    have : (q : ℤ) * (8 * q) = q * (-24 * t) := by linear_combination -ht
    have := mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) this
    omega
  have hq : q = 3 := by
    by_contra hne
    have h9 : 9 ≤ q := by omega
    have h3n : (3 : ℕ) < 6 * q := by omega
    have hstd : ∀ d, 0 < d → d < 6 * q →
        mult Z 3 d = (if d = 3 then 1 else 0) + (if d + 3 = 6 * q then 1 else 0) := by
      rcases column_cases_of_pair (isModularInvariant_transpose hZ) hk ht h3n (by norm_num)
        (by omega) with h1 | ⟨h2, -⟩
      · exact h1
      · have := hhalf 3 h3n h2; omega
    have hcolq : ∀ d, 0 < d → d < 6 * q → mult Z d q = if 2 * d = 6 * q then 1 else 0 := by
      rcases column_cases_of_pair hZ hk h (show q < 6 * q by omega) (by omega) (by omega) with
        h1 | ⟨-, h1⟩
      · have := h1 (3 * q) (by omega) (by omega)
        rw [hZq, if_neg (by omega), if_neg (by omega)] at this; norm_num at this
      · exact h1
    have hc := sum_sn_mul_mult hZ hk 3 q (by norm_num) h3n (by omega) (by omega)
    rw [sum_eq_single (3 * q) (fun d hd hd' => by
        rw [hcolq d (mem_Ioo.1 hd).1 (mem_Ioo.1 hd).2, if_neg (by omega)]; simp)
        (fun h' => absurd hmI h'),
      ← sum_subset (show {3, 6 * q - 3} ⊆ Ioo 0 (6 * q) by
        intro e he; simp only [mem_insert, mem_singleton] at he; simp only [mem_Ioo]; omega)
        (fun d hd hd' => by
          simp only [mem_insert, mem_singleton, not_or] at hd'
          rw [hstd d (mem_Ioo.1 hd).1 (mem_Ioo.1 hd).2, if_neg hd'.1, if_neg (by omega)]; simp),
      sum_pair (by omega), hstd 3 (by norm_num) h3n,
      hstd (6 * q - 3) (by omega) (by omega), hZq, if_pos rfl, if_neg (by omega),
      if_neg (by omega), if_pos (by omega), sn_sub_mul (show 3 ≤ 6 * q by omega) q,
      (show Even (q + 1) from Nat.even_iff.2 (by omega)).neg_one_pow] at hc
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have e1 : sn (6 * q) (((3 : ℕ) : ℤ) * ((3 * q : ℕ) : ℤ)) = -1 := by
      unfold sn
      rw [show Real.pi * ((((3 : ℕ) : ℤ) * ((3 * q : ℕ) : ℤ) : ℤ) : ℝ) / ((6 * q : ℕ) : ℝ) =
        Real.pi / 2 + Real.pi by push_cast; field_simp; ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have e2 : sn (6 * q) (((3 : ℕ) : ℤ) * (q : ℤ)) = 1 := by
      unfold sn
      rw [show Real.pi * ((((3 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) / ((6 * q : ℕ) : ℝ) =
        Real.pi / 2 by push_cast; field_simp; ring, Real.sin_pi_div_two]
    rw [e1, e2] at hc
    norm_num at hc
  subst hq
  -- the two special columns at `n = 18`
  have hodd : ∀ b, b < 18 → b % 2 = 1 → b ≠ 9 → ∀ d, 0 < d → d < 18 →
      mult Z d b = if b = 3 ∨ b = 15 then (if d = 9 then 1 else 0)
        else (if d = b then 1 else 0) + (if d + b = 18 then 1 else 0) := by
    intro b hb hb2 hb9 d hd₀ hd
    by_cases hb3 : b = 3 ∨ b = 15
    · rw [if_pos hb3]
      rcases column_cases_of_pair hZ hk h hb hb2 (by omega) with h1 | ⟨-, h1⟩
      · have e := h1 9 (by norm_num) (by norm_num)
        rw [if_neg (by omega), if_neg (by omega)] at e
        have e' : mult Z 9 b = 1 := by
          rcases hb3 with rfl | rfl
          · exact hZq
          · have := apply_sub_eq hZ hk h (show 0 < 3 * 3 by norm_num)
              (show 3 * 3 < 6 * 3 by norm_num)
              (show 0 < 3 by norm_num) (show 3 < 6 * 3 by norm_num)
            exact this.trans hZq
        omega
      · rw [h1 d hd₀ hd]; exact if_congr (by omega) rfl rfl
    · rw [if_neg hb3]
      rcases column_cases_of_pair hZ hk h hb hb2 (by omega) with h1 | ⟨h2, -⟩
      · exact h1 d hd₀ hd
      · have := hhalf b hb h2; omega
  have hdiag : ∀ d, d < 18 → d % 2 = 1 → d ≠ 9 → mult Z d 9 = if d = 3 ∨ d = 15 then 1 else 0 := by
    intro d hd hd2 hd9
    rw [show (9 : ℕ) = 3 * 3 by norm_num, hmid d hd hd2 (by omega),
      hodd d hd hd2 hd9 d (by omega) hd]
    split_ifs <;> omega
  have h99 : mult Z 9 9 = 1 := by
    rw [← sum_subset (show {3, 15, 9} ⊆ Ioo 0 18 by decide) (fun d hd hd' => ?_)] at hsum_m
    · have e3 := hdiag 3 (by norm_num) (by norm_num) (by norm_num)
      have e15 := hdiag 15 (by norm_num) (by norm_num) (by norm_num)
      norm_num at e3 e15
      have s3 : sn 18 3 = 1 / 2 := by
        unfold sn
        rw [show Real.pi * ((3 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring,
          Real.sin_pi_div_six]
      have s15 : sn 18 15 = 1 / 2 := by
        rw [show (15 : ℤ) = (18 : ℕ) - 3 by norm_num, sn_self_sub (by norm_num), s3]
      have s9 : sn 18 9 = 1 := by simpa using hsm
      norm_num [e3, e15, s3, s15, s9] at hsum_m
      have : (mult Z 9 9 : ℝ) = 1 := by linarith
      exact_mod_cast this
    · simp only [mem_insert, mem_singleton, not_or] at hd'
      obtain ⟨hd₀, hd18⟩ := mem_Ioo.1 hd
      rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
      · simp [hrow0 d (3 * 3) hd₀ hd18 hd2 (by norm_num) (by norm_num)]
      · rw [show (3 * 3 : ℕ) = 9 from rfl, hdiag d hd18 hd2 hd'.2.2,
          if_neg (by omega)]; simp
  have hZ' : ∀ a b, 0 < a → a < 18 → 0 < b → b < 18 → mult Z a b =
      if a % 2 = 0 ∨ b % 2 = 0 then 0 else if b = 9 then
        (if a = 9 then 1 else if a = 3 ∨ a = 15 then 1 else 0)
      else if b = 3 ∨ b = 15 then (if a = 9 then 1 else 0)
      else (if a = b then 1 else 0) + (if a + b = 18 then 1 else 0) := by
    intro a b ha₀ ha hb₀ hb
    by_cases he : a % 2 = 0 ∨ b % 2 = 0
    · rw [if_pos he]
      rcases he with he | he
      · exact hrow0 a b ha₀ ha he hb₀ hb
      · exact column_eq_zero_of_pair hZ hk h hb₀ hb he ha₀ ha
    rw [if_neg he]
    by_cases hb9 : b = 9
    · subst hb9
      by_cases ha9 : a = 9
      · subst ha9; simpa using h99
      · rw [if_pos rfl, if_neg ha9, hdiag a ha (by omega) ha9]
    · rw [if_neg hb9, hodd b hb (by omega) hb9 a ha₀ ha]
  obtain rfl : k = 16 := by omega
  refine ⟨rfl, ?_⟩
  ext a b
  rw [← cast_mult hZ, hZ' (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)]
  simp only [exceptionalE7, submatrix_apply, Fin.cast_eq_self, Matrix.add_apply, vecMulVec_apply,
    labelVector_mul_labelVector, ← Int.cast_add]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  clear * -
  revert a b
  decide

end SharedLemmas.SlTwo

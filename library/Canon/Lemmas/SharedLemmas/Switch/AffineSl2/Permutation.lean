import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.VacuumRow

/-!
# Modular invariants with a single entry in the row of the vacuum

Such a modular invariant is a permutation matrix that moves every shifted label `a` to `a` or
`n - a`, with `n = k + 2`; it is the identity or, for `n ≡ 0 (mod 4)`, the permutation of type `D`.

## Main results

* `SharedLemmas.SlTwo.eq_one_or_eq_dSeriesMatrix_of_single`
-/

open Finset hiding fold
open Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

variable {k n : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

/-- With a single entry in the vacuum row the column sums reproduce the eigenvector. -/
theorem vecMul_sn_of_single (hZ : IsModularInvariant k Z) (hk : k + 2 = n)
    (h : ∀ b, 1 < b → b < n → mult Z 1 b = 0) {b : ℕ} (hb₀ : 0 < b) (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n c * mult Z c b = sn n b := by
  rw [vecMul_sn_eq hZ hk {1} (by intro c hc; simp only [mem_singleton] at hc; simp; omega)
    (fun c hc hc' => h c (by simp at hc hc'; omega) (mem_Ioo.1 hc).2) hb₀ hb]
  simp [mult_one_one hZ]

/-- With a single entry in the vacuum row the row sums reproduce the eigenvector. -/
theorem mulVec_sn_of_single (hZ : IsModularInvariant k Z) (hk : k + 2 = n)
    (h : ∀ b, 1 < b → b < n → mult Z 1 b = 0) {a : ℕ} (ha₀ : 0 < a) (ha : a < n) :
    ∑ c ∈ Ioo 0 n, sn n c * mult Z a c = sn n a :=
  vecMul_sn_of_single (isModularInvariant_transpose hZ) hk
    (fun b hb₀ hb => by
      rw [mult_transpose, apply_one_eq hZ hk (by omega) hb]; exact h b hb₀ hb) ha₀ ha

/-- Every column is the indicator of `a` or of `n - a`. -/
theorem exists_column_of_single (hZ : IsModularInvariant k Z) (hk : k + 2 = n)
    (h : ∀ b, 1 < b → b < n → mult Z 1 b = 0) {a : ℕ} (ha₀ : 0 < a) (ha : a < n) :
    ∃ c, (c = a ∨ c + a = n) ∧ 0 < c ∧ c < n ∧
      ∀ d, 0 < d → d < n → mult Z d a = if d = c then 1 else 0 := by
  have hua := sn_pos ha₀ ha
  have hq : (∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * mult Z d a) * sn n a ≤ sn n a := by
    calc (∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * mult Z d a) * sn n a
        ≤ ∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * ∑ e ∈ Ioo 0 n, sn n e * mult Z d e := by
          rw [sum_mul]
          refine sum_le_sum fun d hd => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast mult_nonneg hZ d a)
          rw [mul_comm]
          exact single_le_sum (f := fun e : ℕ => sn n e * (mult Z d e : ℝ)) (fun e he => mul_nonneg
            (sn_pos (mem_Ioo.1 he).1 (mem_Ioo.1 he).2).le (by exact_mod_cast mult_nonneg hZ d e))
            (mem_Ioo.2 ⟨ha₀, ha⟩)
      _ = sn n a := by
          rw [sum_congr rfl fun d hd =>
            by rw [mulVec_sn_of_single hZ hk h (mem_Ioo.1 hd).1 (mem_Ioo.1 hd).2, mul_comm],
            vecMul_sn_of_single hZ hk h ha₀ ha]
  have hq1 : ∑ d ∈ Ioo 0 n, mult Z d a * mult Z d a ≤ 1 := by
    have : (∑ d ∈ Ioo 0 n, (mult Z d a : ℝ) * mult Z d a) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith) hua
    exact_mod_cast this
  obtain ⟨c, hc, hcne⟩ : ∃ c ∈ Ioo 0 n, mult Z c a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := vecMul_sn_of_single hZ hk h ha₀ ha
    rw [sum_eq_zero fun d hd => by simp [hcon d hd]] at this
    linarith
  have hsq : ∀ d ∈ Ioo 0 n, mult Z d a ≠ 0 → 1 ≤ mult Z d a * mult Z d a := fun d _ hd => by
    have := mult_nonneg hZ d a
    nlinarith [show 1 ≤ mult Z d a by omega]
  have huniq : ∀ d ∈ Ioo 0 n, d ≠ c → mult Z d a = 0 := by
    intro d hd hdc
    by_contra hd0
    have := sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ => mult Z e a * mult Z e a)
      (show {d, c} ⊆ Ioo 0 n by simp [insert_subset_iff, mem_Ioo.1 hd, mem_Ioo.1 hc])
      (fun e _ _ => mul_self_nonneg _)
    rw [sum_pair hdc] at this
    linarith [hsq d hd hd0, hsq c hc hcne]
  have hc1 : mult Z c a = 1 := by
    have := single_le_sum (f := fun e : ℕ => mult Z e a * mult Z e a)
      (fun e _ => mul_self_nonneg _) hc
    have := mult_nonneg hZ c a
    nlinarith [show 1 ≤ mult Z c a by omega]
  have heq : sn n c = sn n a := by
    have := vecMul_sn_of_single hZ hk h ha₀ ha
    rwa [sum_eq_single c (fun d hd hdc => by simp [huniq d hd hdc]) (absurd hc), hc1,
      Int.cast_one, mul_one] at this
  obtain ⟨hc₀, hcn⟩ := mem_Ioo.1 hc
  refine ⟨c, eq_or_eq_of_sn_eq hcn ha heq, hc₀, hcn, fun d hd₀ hd => ?_⟩
  split_ifs with hdc
  · rw [hdc, hc1]
  · exact huniq d (mem_Ioo.2 ⟨hd₀, hd⟩) hdc

/-- A modular invariant with a single entry in the vacuum row is the identity or a permutation of
type `D`. -/
theorem eq_one_or_eq_dSeriesMatrix_of_single (hZ : IsModularInvariant k Z) (hk : k + 2 = n)
    (hn : 2 < n) (h : ∀ b, 1 < b → b < n → mult Z 1 b = 0) :
    Z = 1 ∨ n % 4 = 0 ∧ Z = dSeriesMatrix k := by
  classical
  choose! π hπ hπ₀ hπn hcol using
    fun a (ha : 0 < a ∧ a < n) => exists_column_of_single hZ hk h ha.1 ha.2
  -- a moved label satisfies a congruence
  have hflip : ∀ a, 0 < a → a < n → π a ≠ a → 2 * a ≠ n ∧ π a + a = n ∧
      (n : ℤ) % 4 = (2 * a : ℤ) % 4 := by
    intro a ha₀ ha hne
    have he := (hπ a ⟨ha₀, ha⟩).resolve_left hne
    refine ⟨fun h2 => hne (by omega), he, ?_⟩
    have hz : mult Z (π a) a ≠ 0 := by
      rw [hcol a ⟨ha₀, ha⟩ _ (hπ₀ a ⟨ha₀, ha⟩) (hπn a ⟨ha₀, ha⟩), if_pos rfl]; norm_num
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1
      (mult_sq_modEq hZ hk _ a (hπ₀ a ⟨ha₀, ha⟩) (hπn a ⟨ha₀, ha⟩) ha₀ ha hz)
    push_cast at ht
    have hp : (π a : ℤ) = n - a := by omega
    rw [hp] at ht
    have : (n : ℤ) * (2 * a - n) = n * (4 * t) := by linear_combination ht
    have := mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) this
    omega
  -- the permutation is an involution
  have hinv : ∀ a b, 0 < a → a < n → 0 < b → b < n → π b = a → π a = b := by
    intro a b ha₀ ha hb₀ hb hab
    by_contra hne
    rcases hπ b ⟨hb₀, hb⟩ with hb' | hb'
    · exact hne (by
        rw [hb'] at hab; subst hab; exact hb')
    rcases hπ a ⟨ha₀, ha⟩ with ha' | ha'
    · -- both `a` and `b` go to `a`, against the sums along the row `a`
      have hsum := mulVec_sn_of_single hZ hk h ha₀ ha
      have hne' : a ≠ b := fun e => hne (ha'.trans e)
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ => sn n e * (mult Z a e : ℝ))
        (show {a, b} ⊆ Ioo 0 n by simp [insert_subset_iff, ha₀, ha, hb₀, hb])
        (fun e he _ => mul_nonneg (sn_pos (mem_Ioo.1 he).1 (mem_Ioo.1 he).2).le
          (by exact_mod_cast mult_nonneg hZ a e))
      rw [sum_pair hne', hsum, hcol a ⟨ha₀, ha⟩ a ha₀ ha, if_pos ha'.symm,
        hcol b ⟨hb₀, hb⟩ a ha₀ ha, if_pos hab.symm] at hle
      push_cast at hle
      linarith [sn_pos hb₀ hb]
    · exact hne (by omega)
  have hval : ∀ a b, 0 < a → a < n → 0 < b → b < n → mult Z a b = if b = π a then 1 else 0 := by
    intro a b ha₀ ha hb₀ hb
    rw [hcol b ⟨hb₀, hb⟩ a ha₀ ha]
    exact if_congr ⟨fun e => (hinv a b ha₀ ha hb₀ hb e.symm).symm,
      fun e => (hinv b a hb₀ hb ha₀ ha e.symm).symm⟩ rfl rfl
  -- the kernel is preserved
  have hsn : ∀ a b, 0 < a → a < n → 0 < b → b < n →
      sn n ((a : ℤ) * π b) = sn n ((π a : ℕ) * (b : ℤ)) := by
    intro a b ha₀ ha hb₀ hb
    have hc := sum_sn_mul_mult hZ hk a b ha₀ ha hb₀ hb
    rw [sum_eq_single (π b), sum_eq_single (π a)] at hc
    · rwa [hcol b ⟨hb₀, hb⟩ _ (hπ₀ b ⟨hb₀, hb⟩) (hπn b ⟨hb₀, hb⟩),
        hval a _ ha₀ ha (hπ₀ a ⟨ha₀, ha⟩) (hπn a ⟨ha₀, ha⟩), if_pos rfl, if_pos rfl,
        Int.cast_one, mul_one, one_mul] at hc
    · intro c hc hne; rw [hval a c ha₀ ha (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2, if_neg hne]; simp
    · intro h'; exact absurd (mem_Ioo.2 ⟨hπ₀ a ⟨ha₀, ha⟩, hπn a ⟨ha₀, ha⟩⟩) h'
    · intro c hc hne; rw [hcol b ⟨hb₀, hb⟩ c (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2, if_neg hne]; simp
    · intro h'; exact absurd (mem_Ioo.2 ⟨hπ₀ b ⟨hb₀, hb⟩, hπn b ⟨hb₀, hb⟩⟩) h'
  -- comparison with the label `2`
  have hzero : ∀ a, a < n → 0 < a → sn n ((a : ℤ) * 2) = 0 → 2 * a = n := by
    intro a ha ha₀ h0
    by_contra hne
    rcases Nat.lt_or_ge (2 * a) n with hlt | hge
    · have := sn_pos (n := n) (show 0 < 2 * a by omega) hlt
      rw [show ((2 * a : ℕ) : ℤ) = (a : ℤ) * 2 by push_cast; ring] at this
      linarith
    · have := sn_pos (n := n) (show 0 < 2 * (n - a) by omega) (by omega)
      rw [show ((2 * (n - a) : ℕ) : ℤ) = ((n - a : ℕ) : ℤ) * (2 : ℕ) by push_cast; ring,
        sn_sub_mul ha.le 2] at this
      norm_num at this; linarith
  by_cases hall : ∀ a, 0 < a → a < n → π a = a
  · left
    ext a b
    rw [← cast_mult hZ, hval (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega),
      hall (a + 1) (by omega) (by omega), Matrix.one_apply]
    push_cast
    exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
  push Not at hall
  obtain ⟨a, ha₀, ha, hane⟩ := hall
  obtain ⟨h2a, hae, hmod⟩ := hflip a ha₀ ha hane
  have h2 : π 2 ≠ 2 := by
    intro h2
    have hs := hsn a 2 ha₀ ha two_pos hn
    rw [h2, show π a = n - a by omega, sn_sub_mul ha.le 2] at hs
    norm_num at hs
    exact h2a (hzero a ha ha₀ (by linarith))
  have hn4 : n % 4 = 0 := by
    have := (hflip 2 two_pos hn h2).2.2
    omega
  have hodd : ∀ b, 0 < b → b < n → b % 2 = 1 → π b = b := by
    intro b hb₀ hb hb2
    by_contra hne
    have := (hflip b hb₀ hb hne).2.2
    omega
  have heven : ∀ b, 0 < b → b < n → b % 2 = 0 → π b + b = n := by
    intro b hb₀ hb hb2
    by_contra hne
    have hbe : π b = b := (hπ b ⟨hb₀, hb⟩).resolve_right hne
    have hs := hsn 2 b two_pos hn hb₀ hb
    obtain ⟨-, h2e, -⟩ := hflip 2 two_pos hn h2
    rw [hbe, show π 2 = n - 2 by omega, sn_sub_mul (show 2 ≤ n by omega) b,
      (show Odd (b + 1) from Nat.odd_iff.2 (by omega)).neg_one_pow] at hs
    push_cast at hs
    rw [mul_comm (2 : ℤ)] at hs
    have := hzero b hb hb₀ (by linarith)
    omega
  refine .inr ⟨hn4, ?_⟩
  ext a b
  rw [← cast_mult hZ, hval (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega),
    dSeriesMatrix, Matrix.of_apply, if_neg (show ¬ 4 ∣ k by omega)]
  push_cast
  rcases Nat.even_or_odd (a : ℕ) with ha2 | ha2
  · rw [if_pos ha2, hodd _ (by omega) (by omega) (by rw [Nat.even_iff] at ha2; omega)]
    exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl
  · rw [if_neg (Nat.not_even_iff_odd.2 ha2)]
    have := heven (a + 1) (by omega) (by omega) (by rw [Nat.odd_iff] at ha2; omega)
    exact if_congr (by omega) rfl rfl

end SharedLemmas.SlTwo

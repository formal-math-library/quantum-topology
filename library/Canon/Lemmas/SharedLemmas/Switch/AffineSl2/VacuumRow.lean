import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.Galois
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The row of the vacuum of a modular invariant

The sign rule leaves few possible entries in the row of the vacuum. Positivity of the column sums
against the vacuum eigenvector `sin (π c / n)`, with `n = k + 2`, leaves four patterns: a single
entry, the pair `{1, n - 1}`, and the exceptional patterns at `n = 12` and `n = 30`.

## Main results

* `SharedLemmas.SlTwo.vacuumRow_cases`: the four patterns.
* `SharedLemmas.SlTwo.column_eq_zero`: a vanishing sum kills a column.
-/

open Finset hiding fold
open Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

variable {n : ℕ}

/-- The kernel at `n - x` is the kernel at `x`. -/
theorem sn_self_sub (hn : n ≠ 0) (x : ℤ) : sn n (n - x) = sn n x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold sn
  rw [show Real.pi * ((n - x : ℤ) : ℝ) / n = Real.pi - Real.pi * x / n by push_cast; field_simp]
  exact Real.sin_pi_sub _

/-- Reflecting a label changes the kernel by the parity of the other label. -/
theorem sn_sub_mul {a : ℕ} (ha : a ≤ n) (b : ℕ) :
    sn n (((n - a : ℕ) : ℤ) * b) = (-1) ^ (b + 1) * sn n ((a : ℤ) * b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sn
  rw [show Real.pi * ((((n - a : ℕ) : ℤ) * b : ℤ) : ℝ) / n =
    (b : ℕ) * Real.pi - Real.pi * (((a : ℤ) * b : ℤ) : ℝ) / n by
      push_cast [Nat.cast_sub ha]; field_simp, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

/-- The kernel is strictly increasing up to `n / 2`. -/
theorem sn_lt_sn {a b : ℕ} (hab : a < b) (hb : 2 * b ≤ n) : sn n a < sn n b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : 2 * (b : ℝ) ≤ n := by exact_mod_cast hb
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> push_cast
  · linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * a / n by positivity]
  · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
  · rw [div_lt_div_iff_of_pos_right hn]; exact mul_lt_mul_of_pos_left hab' Real.pi_pos

variable {k : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

/-- The row of the vacuum read over a set that contains its support. -/
theorem vecMul_sn_eq (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (T : Finset ℕ)
    (hT : T ⊆ Ioo 0 n) (h : ∀ c ∈ Ioo 0 n, c ∉ T → mult Z 1 c = 0) {b : ℕ} (hb₀ : 0 < b)
    (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n c * mult Z c b = ∑ c ∈ T, (mult Z 1 c : ℝ) * sn n ((c : ℤ) * b) := by
  rw [vecMul_sn hZ hk hb₀ hb]
  exact (sum_subset hT fun c hc hc' => by simp [h c hc hc']).symm

/-- The column sums against the vacuum eigenvector are non-negative. -/
theorem vecMul_sn_nonneg (hZ : IsModularInvariant k Z) (n b : ℕ) :
    0 ≤ ∑ c ∈ Ioo 0 n, sn n c * mult Z c b :=
  sum_nonneg fun c hc => mul_nonneg (sn_pos (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2).le
    (by exact_mod_cast mult_nonneg hZ c b)

/-- A column with vanishing sum against the vacuum eigenvector is zero. -/
theorem column_eq_zero (hZ : IsModularInvariant k Z) {b : ℕ}
    (h : ∑ c ∈ Ioo 0 n, sn n c * mult Z c b = 0) {c : ℕ} (hc₀ : 0 < c) (hc : c < n) :
    mult Z c b = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun d hd => mul_nonneg
    (sn_pos (mem_Ioo.1 hd).1 (mem_Ioo.1 hd).2).le (by exact_mod_cast mult_nonneg hZ d b)).1 h c
      (mem_Ioo.2 ⟨hc₀, hc⟩)
  exact_mod_cast (mul_eq_zero.1 this).resolve_left (sn_pos hc₀ hc).ne'

/-- The four patterns of the row of the vacuum. -/
theorem vacuumRow_cases (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (hn : 2 < n) :
    (∀ b, 1 < b → b < n → mult Z 1 b = 0) ∨
      (n % 4 = 2 ∧ mult Z 1 (n - 1) = 1 ∧ ∀ b, 1 < b → b + 1 < n → mult Z 1 b = 0) ∨
      (n = 12 ∧ mult Z 1 7 = 1 ∧ ∀ b, 1 < b → b < n → b ≠ 7 → mult Z 1 b = 0) ∨
      (n = 30 ∧ mult Z 1 11 = 1 ∧ mult Z 1 19 = 1 ∧ mult Z 1 29 = 1 ∧
        ∀ b, 1 < b → b < n → b ≠ 11 → b ≠ 19 → b ≠ 29 → mult Z 1 b = 0) := by
  have hn0 : n ≠ 0 := by omega
  have hsupp : ∀ b, 1 < b → b < n → mult Z 1 b ≠ 0 →
      (n % 4 = 2 ∧ b + 1 = n) ∨ (n = 12 ∧ b = 7) ∨ (n = 30 ∧ (b = 11 ∨ b = 19)) := by
    intro b hb₀ hb h
    rcases one_apply_cases hZ hk (by omega) hb h with h | h
    · omega
    · exact h
  by_cases h30 : n = 30
  · subst h30
    have hzero : ∀ b, 1 < b → b < 30 → b ≠ 11 → b ≠ 19 → b ≠ 29 → mult Z 1 b = 0 := by
      intro b hb₀ hb h1 h2 h3
      by_contra h
      rcases hsupp b hb₀ hb h with h' | h' | h' <;> omega
    have hval : ∀ b : ℕ, 0 < b → b < 30 →
        0 ≤ sn 30 b + mult Z 1 11 * sn 30 (11 * b) + mult Z 1 19 * sn 30 (19 * b) +
          mult Z 1 29 * sn 30 (29 * b) := by
      intro b hb₀ hb
      have h0 := vecMul_sn_nonneg hZ 30 b
      rw [vecMul_sn_eq hZ hk {1, 11, 19, 29} (by decide) (fun c hc hc' => by
        simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
        exact hzero c (by omega) hc.2 (by omega) (by omega) (by omega)) hb₀ hb] at h0
      simp [mult_one_one hZ] at h0
      linarith
    have red : ∀ (x : ℤ) (v : ℕ) (e : ℤ), (fold 30 x = v ∨ fold 30 x + v = 30) →
        sgn 30 x = e → sn 30 x = e * sn 30 v := by
      intro x v e h1 h2
      rw [sn_eq (by norm_num) x, h2]
      rcases h1 with h1 | h1
      · rw [h1]
      · rw [← sn_self_sub (n := 30) (by norm_num) v,
          show ((fold 30 x : ℕ) : ℤ) = (30 : ℕ) - (v : ℤ) by omega]
    have e1 := hval 3 (by norm_num) (by norm_num)
    have e2 := hval 6 (by norm_num) (by norm_num)
    have e3 := hval 10 (by norm_num) (by norm_num)
    have e4 := hval 4 (by norm_num) (by norm_num)
    have e5 := hval 2 (by norm_num) (by norm_num)
    norm_num at e1 e2 e3 e4 e5
    rw [red 33 3 (-1) (by decide) (by decide), red 57 3 (-1) (by decide) (by decide),
      red 87 3 1 (by decide) (by decide)] at e1
    rw [red 66 6 1 (by decide) (by decide), red 114 6 (-1) (by decide) (by decide),
      red 174 6 (-1) (by decide) (by decide)] at e2
    rw [red 110 10 (-1) (by decide) (by decide), red 190 10 1 (by decide) (by decide),
      red 290 10 (-1) (by decide) (by decide)] at e3
    rw [red 44 14 (-1) (by decide) (by decide), red 76 14 1 (by decide) (by decide),
      red 116 4 (-1) (by decide) (by decide)] at e4
    rw [red 22 8 1 (by decide) (by decide), red 38 8 (-1) (by decide) (by decide),
      red 58 2 (-1) (by decide) (by decide)] at e5
    have p3 : 0 < sn 30 3 := by simpa using sn_pos (n := 30) (a := 3) (by norm_num) (by norm_num)
    have p6 : 0 < sn 30 6 := by simpa using sn_pos (n := 30) (a := 6) (by norm_num) (by norm_num)
    have p10 : 0 < sn 30 10 := by
      simpa using sn_pos (n := 30) (a := 10) (by norm_num) (by norm_num)
    have l4 : sn 30 4 < sn 30 14 := by
      simpa using sn_lt_sn (n := 30) (a := 4) (b := 14) (by norm_num) (by norm_num)
    have l2 : sn 30 2 < sn 30 8 := by
      simpa using sn_lt_sn (n := 30) (a := 2) (b := 8) (by norm_num) (by norm_num)
    obtain ⟨α, hα⟩ : ∃ α, mult Z 1 11 = α := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, mult Z 1 19 = β := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, mult Z 1 29 = γ := ⟨_, rfl⟩
    rw [hα, hβ, hγ] at e1 e2 e3 e4 e5
    push_cast at e1 e2 e3 e4 e5
    have i1 : α + β ≤ 1 + γ := by
      have h : (0 : ℝ) ≤ 1 - α - β + γ := nonneg_of_mul_nonneg_left (by nlinarith) p3
      have : (α : ℝ) + β ≤ 1 + γ := by linarith
      exact_mod_cast this
    have i2 : β + γ ≤ 1 + α := by
      have h : (0 : ℝ) ≤ 1 + α - β - γ := nonneg_of_mul_nonneg_left (by nlinarith) p6
      have : (β : ℝ) + γ ≤ 1 + α := by linarith
      exact_mod_cast this
    have i3 : α + γ ≤ 1 + β := by
      have h : (0 : ℝ) ≤ 1 - α + β - γ := nonneg_of_mul_nonneg_left (by nlinarith) p10
      have : (α : ℝ) + γ ≤ 1 + β := by linarith
      exact_mod_cast this
    have a0 : 0 ≤ α := hα ▸ mult_nonneg hZ 1 11
    have b0 : 0 ≤ β := hβ ▸ mult_nonneg hZ 1 19
    have c0 : 0 ≤ γ := hγ ▸ mult_nonneg hZ 1 29
    rcases (show γ = 0 ∨ γ = 1 by omega) with rfl | rfl
    · rcases (show (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        intro b hb₀ hb
        by_cases h1 : b = 11
        · exact h1 ▸ hα
        by_cases h2 : b = 19
        · exact h2 ▸ hβ
        by_cases h3 : b = 29
        · exact h3 ▸ hγ
        exact hzero b hb₀ hb h1 h2 h3
      · norm_num at e4; linarith
      · norm_num at e5; linarith
    · obtain rfl : α = β := by omega
      rcases (show α = 0 ∨ α = 1 by omega) with rfl | rfl
      · right; left
        refine ⟨by norm_num, hγ, fun b hb₀ hb => ?_⟩
        by_cases h1 : b = 11
        · exact h1 ▸ hα
        by_cases h2 : b = 19
        · exact h2 ▸ hβ
        exact hzero b hb₀ (by omega) h1 h2 (by omega)
      · exact .inr (.inr (.inr ⟨rfl, hα, hβ, hγ, hzero⟩))
  by_cases h12 : n = 12
  · subst h12
    have hzero : ∀ b, 1 < b → b < 12 → b ≠ 7 → mult Z 1 b = 0 := by
      intro b hb₀ hb h1
      by_contra h
      rcases hsupp b hb₀ hb h with h' | h' | h' <;> omega
    by_cases h7 : mult Z 1 7 = 0
    · left
      intro b hb₀ hb
      by_cases h1 : b = 7
      · exact h1 ▸ h7
      exact hzero b hb₀ hb h1
    have h0 := vecMul_sn_nonneg hZ 12 2
    rw [vecMul_sn_eq hZ hk {1, 7} (by decide) (fun c hc hc' => by
      simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
      exact hzero c (by omega) hc.2 (by omega)) (by norm_num) (by norm_num)] at h0
    simp [mult_one_one hZ] at h0
    rw [show sn 12 14 = -sn 12 2 by
      rw [sn_eq (by norm_num) 14, show fold 12 14 = 10 by decide,
        show sgn 12 14 = -1 by decide, ← sn_self_sub (n := 12) (by norm_num) 2]; simp] at h0
    have p2 : 0 < sn 12 2 := by simpa using sn_pos (n := 12) (a := 2) (by norm_num) (by norm_num)
    have : (mult Z 1 7 : ℝ) ≤ 1 := by nlinarith
    have : mult Z 1 7 ≤ 1 := by exact_mod_cast this
    have := mult_nonneg hZ 1 7
    exact .inr (.inr (.inl ⟨rfl, by omega, hzero⟩))
  by_cases hlast : mult Z 1 (n - 1) = 0
  · left
    intro b hb₀ hb
    by_contra h
    rcases hsupp b hb₀ hb h with h' | h' | h'
    · exact h (show b = n - 1 by omega ▸ hlast)
    all_goals omega
  right; left
  have hn2 : n % 4 = 2 := by
    rcases hsupp (n - 1) (by omega) (by omega) hlast with h' | h' | h' <;> omega
  have hzero : ∀ b, 1 < b → b + 1 < n → mult Z 1 b = 0 := by
    intro b hb₀ hb
    by_contra h
    rcases hsupp b hb₀ (by omega) h with h' | h' | h' <;> omega
  refine ⟨hn2, ?_, hzero⟩
  have h0 := vecMul_sn_nonneg hZ n 2
  rw [vecMul_sn_eq hZ hk {1, n - 1} (by
      intro c hc; simp only [mem_insert, mem_singleton] at hc; simp only [mem_Ioo]; omega)
    (fun c hc hc' => by
      simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
      exact hzero c (by omega) (by omega)) (by norm_num) hn, sum_pair (by omega),
    sn_sub_mul (show 1 ≤ n by omega) 2] at h0
  simp [mult_one_one hZ] at h0
  have p2 : 0 < sn n 2 := by simpa using sn_pos (n := n) (a := 2) (by norm_num) hn
  have : (mult Z 1 (n - 1) : ℝ) ≤ 1 := by nlinarith
  have : mult Z 1 (n - 1) ≤ 1 := by exact_mod_cast this
  have := mult_nonneg hZ 1 (n - 1)
  omega

end SharedLemmas.SlTwo

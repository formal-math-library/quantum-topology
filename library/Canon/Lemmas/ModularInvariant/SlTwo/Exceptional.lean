import Canon.Lemmas.ModularInvariant.SlTwo.VacuumRow

/-!
# Invariants with an exceptional row of the vacuum

At `n = 12` and `n = 30` the exceptional rows of the vacuum force the matrices of types `E₆` and
`E₈`: most columns and rows have zero sum against the vacuum eigenvector, congruences remove
further entries, and the Galois symmetry copies the row of the vacuum to the units.

## Main results

* `ModularInvariant.SlTwo.IsInvariant.eq_candE6`, `ModularInvariant.SlTwo.IsInvariant.eq_candE8`
-/

open Finset

namespace ModularInvariant.SlTwo.IsInvariant

variable {n : ℕ} {Z : ℕ → ℕ → ℤ}

/-- The Galois image of an entry of the vacuum row, when both signs are one. -/
theorem galois_one (hZ : IsInvariant n Z) {h c a b : ℕ} (hh : h.Coprime (2 * n)) (hn : 1 < n)
    (hc₀ : 0 < c) (hc : c < n) (ha : fold n (h : ℤ) = a) (hb : fold n ((h : ℤ) * c) = b)
    (hsa : sgn n (h : ℤ) = 1) (hsb : sgn n ((h : ℤ) * c) = 1) : Z a b = Z 1 c := by
  simpa [ha, hb, hsa, hsb] using hZ.galois hh Nat.one_pos hn hc₀ hc

/-- A column with vanishing sum of the vacuum row against the kernel is zero. -/
theorem eq_zero_of_vacuum_sum (hZ : IsInvariant n Z) (T : Finset ℕ) (hT : T ⊆ Ioo 0 n)
    (h : ∀ c ∈ Ioo 0 n, c ∉ T → Z 1 c = 0) {b : ℕ} (hb₀ : 0 < b) (hb : b < n)
    (hsum : ∑ c ∈ T, (Z 1 c : ℝ) * sn n ((c : ℤ) * b) = 0) {a : ℕ} (ha₀ : 0 < a) (ha : a < n) :
    Z a b = 0 :=
  hZ.column_eq_zero (by rw [hZ.vecMul_sn_eq T hT h hb₀ hb, hsum]) ha₀ ha

/-- The pattern `{1, 7}` at `n = 12` gives the matrix of type `E₆`. -/
theorem eq_candE6 (hZ : IsInvariant 12 Z) (h7 : Z 1 7 = 1)
    (h : ∀ b, 1 < b → b < 12 → b ≠ 7 → Z 1 b = 0) {a b : ℕ} (ha₀ : 0 < a) (ha : a < 12)
    (hb₀ : 0 < b) (hb : b < 12) : Z a b = candE6 a b := by
  have key : ∀ Y : ℕ → ℕ → ℤ, IsInvariant 12 Y → Y 1 7 = 1 →
      (∀ b, 1 < b → b < 12 → b ≠ 7 → Y 1 b = 0) →
      (∀ b ∈ [2, 3, 6, 9, 10], ∀ c : ℕ, 0 < c → c < 12 → Y c b = 0) ∧
        Y 4 4 + Y 8 4 = 2 ∧
        (∀ a : ℕ, 0 < a → a < 12 → (Y a 4 : ℝ) * sn 12 4 * 2 = (Y a 4 + Y a 8) * sn 12 4 →
          Y a 4 = Y a 8) := by
    intro Y hY h7 h
    have hsupp : ∀ c ∈ Ioo 0 12, c ∉ ({1, 7} : Finset ℕ) → Y 1 c = 0 := by
      intro c hc hc'
      simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
      exact h c (by omega) hc.2 (by omega)
    have hsum : ∀ b : ℕ, 0 < b → b < 12 →
        ∑ c ∈ Ioo (0 : ℕ) 12, sn 12 c * Y c b = sn 12 b + sn 12 (7 * b) := by
      intro b hb₀ hb
      rw [hY.vecMul_sn_eq {1, 7} (by decide) hsupp hb₀ hb, sum_pair (by norm_num)]
      simp [hY.vacuum, h7]
    have hz : ∀ b ∈ [2, 3, 6, 9, 10], ∀ c : ℕ, 0 < c → c < 12 → Y c b = 0 := by
      intro b hb c hc₀ hc
      refine hY.column_eq_zero ?_ hc₀ hc
      obtain ⟨hb0, hb12, hf, hs⟩ : 0 < b ∧ b < 12 ∧
          (fold 12 (7 * (b : ℤ)) = b ∨ fold 12 (7 * (b : ℤ)) + b = 12) ∧
            sgn 12 (7 * (b : ℤ)) = -1 := by
        revert b; decide
      rw [hsum b hb0 hb12, sn_eq (by norm_num) (7 * (b : ℤ)), hs]
      rcases hf with hf | hf
      · rw [hf]; simp
      · rw [show ((fold 12 (7 * (b : ℤ)) : ℕ) : ℤ) = (12 : ℕ) - (b : ℤ) by omega,
          sn_self_sub (by norm_num)]; simp
    refine ⟨hz, ?_, ?_⟩
    · have p4 : 0 < sn 12 4 := by
        simpa using sn_pos (n := 12) (a := 4) (by norm_num) (by norm_num)
      have e := hsum 4 (by norm_num) (by norm_num)
      rw [← sum_subset (show {4, 8} ⊆ Ioo 0 12 by decide) (fun c hc hc' => ?_),
        sum_pair (by norm_num)] at e
      · norm_num at e
        rw [show sn 12 28 = sn 12 4 by rw [sn_eq (by norm_num) 28,
            show fold 12 28 = 4 by decide, show sgn 12 28 = 1 by decide]; simp,
          show sn 12 8 = sn 12 4 by
            rw [show (8 : ℤ) = (12 : ℕ) - 4 by norm_num, sn_self_sub (by norm_num)]] at e
        have h2 : ((Y 4 4 : ℝ) + Y 8 4) = 2 := mul_left_cancel₀ p4.ne' (by linarith)
        exact_mod_cast h2
      · simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton, not_or] at hc'
        by_contra hne
        have := hY.sq_modEq c 4 hc.1 hc.2 (by norm_num) (by norm_num) (fun h0 => hne (by simp [h0]))
        obtain ⟨hc0, hc12⟩ := hc
        revert this
        interval_cases c <;> first | omega | decide
    · intro a ha₀ ha heq
      have p4 : 0 < sn 12 4 := by
        simpa using sn_pos (n := 12) (a := 4) (by norm_num) (by norm_num)
      have : (Y a 4 : ℝ) = Y a 8 := mul_left_cancel₀ p4.ne' (by linarith)
      exact_mod_cast this
  obtain ⟨hcol, hs, hsym⟩ := key Z hZ h7 h
  obtain ⟨hrow, hs', -⟩ := key (fun a b => Z b a) hZ.transpose
    (by rw [hZ.apply_one_eq (by norm_num) (by norm_num), h7])
    (fun b hb₀ hb hb7 => by rw [hZ.apply_one_eq (by omega) hb]; exact h b hb₀ hb hb7)
  -- the row `4` against the column `2`
  have hpair : ∀ a ∈ [4, 8], Z a 4 = Z a 8 := by
    intro a hmem
    obtain ⟨ha₀, ha⟩ : 0 < a ∧ a < 12 := by revert a; decide
    refine hsym a ha₀ ha ?_
    have e := hZ.comm a 2 ha₀ ha (by norm_num) (by norm_num)
    rw [sum_eq_zero fun c hc => by
        rw [hcol 2 (by simp) c (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2]; simp,
      ← sum_subset (show {4, 8} ⊆ Ioo 0 12 by decide) (fun c hc hc' => ?_),
      sum_pair (by norm_num)] at e
    · norm_num at e
      rw [show sn 12 8 = sn 12 4 by
          rw [show (8 : ℤ) = (12 : ℕ) - 4 by norm_num, sn_self_sub (by norm_num)],
        show sn 12 16 = -sn 12 4 by
          rw [sn_eq (by norm_num) 16, show fold 12 16 = 8 by decide,
            show sgn 12 16 = -1 by decide, show ((8 : ℕ) : ℤ) = (12 : ℕ) - 4 by norm_num,
            sn_self_sub (by norm_num)]
          simp] at e
      linarith
    · simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton, not_or] at hc'
      by_contra hne
      have := hZ.sq_modEq a c ha₀ ha hc.1 hc.2 (fun h0 => hne (by simp [h0]))
      obtain ⟨hc0, hc12⟩ := hc
      have hlist : a = 4 ∨ a = 8 := by simpa using hmem
      rcases hlist with rfl | rfl <;> (revert this; interval_cases c <;> first | omega | decide)
  have h44 : Z 4 4 = 1 ∧ Z 4 8 = 1 ∧ Z 8 4 = 1 ∧ Z 8 8 = 1 := by
    have := hpair 4 (by simp); have := hpair 8 (by simp)
    omega
  by_cases hc : candE6 a b = 0
  · rw [hc]
    by_contra hne
    have hmod := hZ.sq_modEq a b ha₀ ha hb₀ hb hne
    have hdec : ∀ a : Fin 12, ∀ b : Fin 12, candE6 a b = 0 → (a : ℕ) = 0 ∨ (b : ℕ) = 0 ∨
        (a : ℕ) ∈ [2, 3, 6, 9, 10] ∨ (b : ℕ) ∈ [2, 3, 6, 9, 10] ∨
          (a : ℕ) * a % 48 ≠ (b : ℕ) * b % 48 := by decide
    rcases hdec ⟨a, ha⟩ ⟨b, hb⟩ hc with h' | h' | h' | h' | h'
    · exact ha₀.ne' h'
    · exact hb₀.ne' h'
    · exact hne (hrow a h' b hb₀ hb)
    · exact hne (hcol b h' a ha₀ ha)
    · exact h' hmod
  have hdec : ∀ a : Fin 12, ∀ b : Fin 12, candE6 a b = 0 ∨ (candE6 a b = 1 ∧
      ((((a : ℕ) = 4 ∨ (a : ℕ) = 8) ∧ ((b : ℕ) = 4 ∨ (b : ℕ) = 8)) ∨
        ((a : ℕ).Coprime 24 ∧ ∃ c ∈ [1, 7], fold 12 ((a : ℕ) : ℤ) = a ∧
          fold 12 (((a : ℕ) : ℤ) * (c : ℕ)) = b ∧ sgn 12 ((a : ℕ) : ℤ) = 1 ∧
            sgn 12 (((a : ℕ) : ℤ) * (c : ℕ)) = 1))) := by decide
  obtain ⟨h1, h'⟩ := (hdec ⟨a, ha⟩ ⟨b, hb⟩).resolve_left hc
  simp only at h1 h'
  rw [h1]
  rcases h' with ⟨rfl | rfl, rfl | rfl⟩ | ⟨hcop, c, hcmem, e1, e2, e3, e4⟩
  · exact h44.1
  · exact h44.2.1
  · exact h44.2.2.1
  · exact h44.2.2.2
  · obtain ⟨hc₀, hc12⟩ : 0 < c ∧ c < 12 := by simp at hcmem; omega
    rw [hZ.galois_one hcop (by norm_num) hc₀ hc12 e1 e2 e3 e4]
    have hcc : c = 1 ∨ c = 7 := by simpa using hcmem
    rcases hcc with rfl | rfl
    · exact hZ.vacuum
    · exact h7

/-- The pattern `{1, 11, 19, 29}` at `n = 30` gives the matrix of type `E₈`. -/
theorem eq_candE8 (hZ : IsInvariant 30 Z) (h11 : Z 1 11 = 1) (h19 : Z 1 19 = 1)
    (h29 : Z 1 29 = 1) (h : ∀ b, 1 < b → b < 30 → b ≠ 11 → b ≠ 19 → b ≠ 29 → Z 1 b = 0)
    {a b : ℕ} (ha₀ : 0 < a) (ha : a < 30) (hb₀ : 0 < b) (hb : b < 30) :
    Z a b = candE8 a b := by
  have key : ∀ Y : ℕ → ℕ → ℤ, IsInvariant 30 Y → Y 1 11 = 1 → Y 1 19 = 1 → Y 1 29 = 1 →
      (∀ b, 1 < b → b < 30 → b ≠ 11 → b ≠ 19 → b ≠ 29 → Y 1 b = 0) →
      ∀ b c : ℕ, 0 < b → b < 30 → (b % 2 = 0 ∨ b % 3 = 0 ∨ b % 5 = 0) → 0 < c → c < 30 →
        Y c b = 0 := by
    intro Y hY h11 h19 h29 h b c hb₀ hb hdiv hc₀ hc
    refine hY.eq_zero_of_vacuum_sum {1, 11, 19, 29} (by decide) ?_ hb₀ hb ?_ hc₀ hc
    · intro d hd hd'
      simp only [mem_Ioo] at hd; simp only [mem_insert, mem_singleton] at hd'
      exact h d (by omega) hd.2 (by omega) (by omega) (by omega)
    have e29 := sn_sub_mul (n := 30) (a := 1) (by norm_num) b
    have e19 := sn_sub_mul (n := 30) (a := 11) (by norm_num) b
    norm_num at e29 e19
    simp [hY.vacuum, h11, h19, h29, e29, e19]
    rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
    · rw [(show Odd (b + 1) from Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
    · rw [(show Even (b + 1) from Nat.even_iff.2 (by omega)).neg_one_pow]
      obtain ⟨hf, hs⟩ : (fold 30 (11 * (b : ℤ)) = b ∨ fold 30 (11 * (b : ℤ)) + b = 30) ∧
          sgn 30 (11 * (b : ℤ)) = -1 := by
        have : ∀ b : ℕ, b < 30 → b % 2 = 1 → (b % 3 = 0 ∨ b % 5 = 0) →
            (fold 30 (11 * (b : ℤ)) = b ∨ fold 30 (11 * (b : ℤ)) + b = 30) ∧
              sgn 30 (11 * (b : ℤ)) = -1 := by decide
        exact this b hb hb2 (by omega)
      rw [sn_eq (by norm_num) (11 * (b : ℤ)), hs]
      rcases hf with hf | hf
      · rw [hf]; simp
      · rw [show ((fold 30 (11 * (b : ℤ)) : ℕ) : ℤ) = (30 : ℕ) - (b : ℤ) by omega,
          sn_self_sub (by norm_num)]; simp
  have hcol := key Z hZ h11 h19 h29 h
  have hrow := key (fun a b => Z b a) hZ.transpose
    (by rw [hZ.apply_one_eq (by norm_num) (by norm_num), h11])
    (by rw [hZ.apply_one_eq (by norm_num) (by norm_num), h19])
    (by rw [hZ.apply_one_eq (by norm_num) (by norm_num), h29])
    (fun b hb₀ hb h1 h2 h3 => by
      rw [hZ.apply_one_eq (by omega) hb]; exact h b hb₀ hb h1 h2 h3)
  by_cases hc : candE8 a b = 0
  · rw [hc]
    by_contra hne
    have hmod := hZ.sq_modEq a b ha₀ ha hb₀ hb hne
    have hdec : ∀ a : ℕ, a < 30 → ∀ b : ℕ, b < 30 → (candE8 a b ≠ 0 ∨ a = 0 ∨ b = 0 ∨
        (a % 2 = 0 ∨ a % 3 = 0 ∨ a % 5 = 0) ∨ (b % 2 = 0 ∨ b % 3 = 0 ∨ b % 5 = 0) ∨
          a * a % 120 ≠ b * b % 120) := by decide
    rcases hdec a ha b hb with h' | h' | h' | h' | h' | h'
    · exact h' hc
    · omega
    · omega
    · exact hne (hrow a b ha₀ ha h' hb₀ hb)
    · exact hne (hcol b a hb₀ hb h' ha₀ ha)
    · exact h' hmod
  have hdec : ∀ a : ℕ, a < 30 → ∀ b : ℕ, b < 30 → candE8 a b = 0 ∨ (candE8 a b = 1 ∧
      a.Coprime 60 ∧ ∃ c ∈ [1, 11, 19, 29],
        fold 30 (a : ℤ) = a ∧ fold 30 ((a : ℤ) * (c : ℕ)) = b ∧ sgn 30 (a : ℤ) = 1 ∧
          sgn 30 ((a : ℤ) * (c : ℕ)) = 1) := by decide
  obtain ⟨h1, hcop, c, hcmem, e1, e2, e3, e4⟩ := (hdec a ha b hb).resolve_left hc
  obtain ⟨hc₀, hc30⟩ : 0 < c ∧ c < 30 := by simp at hcmem; omega
  rw [h1, hZ.galois_one hcop (by norm_num) hc₀ hc30 e1 e2 e3 e4]
  have hcc : c = 1 ∨ c = 11 ∨ c = 19 ∨ c = 29 := by simpa using hcmem
  rcases hcc with rfl | rfl | rfl | rfl
  · exact hZ.vacuum
  · exact h11
  · exact h19
  · exact h29

end ModularInvariant.SlTwo.IsInvariant

import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.VacuumRow

/-!
# Modular invariants with an exceptional row of the vacuum

At the levels `10` and `28` the exceptional rows of the vacuum force the matrices of types `E₆` and
`E₈`. Both matrices are read off from the squares of the shifted labels: an entry is one when these
agree modulo `4 (k + 2)` and the label is not one of those whose row vanishes.

## Main results

* `SharedLemmas.SlTwo.exceptionalE6_apply`, `SharedLemmas.SlTwo.exceptionalE8_apply`: the entries.
* `SharedLemmas.SlTwo.eq_exceptionalE6`, `SharedLemmas.SlTwo.eq_exceptionalE8`
-/

open Finset hiding fold
open Matrix AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas.SlTwo

/-- An entry of the matrix of type `E₆` is one exactly when the squares of the shifted labels agree
modulo `48` and the first is none of `2`, `3`, `6`, `9`, `10`. -/
theorem exceptionalE6_apply (a b : Fin 11) : exceptionalE6 a b =
    ((if (a : ℕ) + 1 ∉ [2, 3, 6, 9, 10] ∧
      ((a : ℕ) + 1) * (a + 1) % 48 = ((b : ℕ) + 1) * (b + 1) % 48 then 1 else 0 : ℤ) : ℂ) := by
  simp only [exceptionalE6, Matrix.add_apply, vecMulVec_apply, labelVector_mul_labelVector,
    ← Int.cast_add]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  revert a b
  decide

/-- An entry of the matrix of type `E₈` is one exactly when the squares of the shifted labels agree
modulo `120` and the first is prime to `30`. -/
theorem exceptionalE8_apply (a b : Fin 29) : exceptionalE8 a b =
    ((if ((a : ℕ) + 1).Coprime 30 ∧
      ((a : ℕ) + 1) * (a + 1) % 120 = ((b : ℕ) + 1) * (b + 1) % 120 then 1 else 0 : ℤ) : ℂ) := by
  simp only [exceptionalE8, Matrix.add_apply, vecMulVec_apply, labelVector_mul_labelVector,
    ← Int.cast_add]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  revert a b
  decide

variable {k n : ℕ} {Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}

/-- The Galois image of an entry of the vacuum row, when both signs are one. -/
theorem galois_one (hZ : IsModularInvariant k Z) (hk : k + 2 = n) {h c a b : ℕ}
    (hh : h.Coprime (2 * n)) (hn : 1 < n) (hc₀ : 0 < c) (hc : c < n) (ha : fold n (h : ℤ) = a)
    (hb : fold n ((h : ℤ) * c) = b) (hsa : sgn n (h : ℤ) = 1) (hsb : sgn n ((h : ℤ) * c) = 1) :
    mult Z a b = mult Z 1 c := by
  simpa [ha, hb, hsa, hsb] using galois hZ hk hh Nat.one_pos hn hc₀ hc

/-- A row with vanishing sum of the vacuum row against the kernel is zero. -/
theorem row_eq_zero_of_sum (hZ : IsModularInvariant k Z) (hk : k + 2 = n) (T : Finset ℕ)
    (hT : T ⊆ Ioo 0 n) (h : ∀ c ∈ Ioo 0 n, c ∉ T → mult Z 1 c = 0) {a : ℕ} (ha₀ : 0 < a)
    (ha : a < n) (hsum : ∑ c ∈ T, (mult Z 1 c : ℝ) * sn n ((c : ℤ) * a) = 0) {b : ℕ}
    (hb₀ : 0 < b) (hb : b < n) : mult Z a b = 0 := by
  have hone : ∀ c ∈ Ioo 0 n, mult Zᵀ 1 c = mult Z 1 c := fun c hc =>
    apply_one_eq hZ hk (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2
  refine column_eq_zero (Z := Zᵀ) (isModularInvariant_transpose hZ) ?_ hb₀ hb
  rw [vecMul_sn_eq (isModularInvariant_transpose hZ) hk T hT
    (fun c hc hc' => by rw [hone c hc, h c hc hc']) ha₀ ha, ← hsum]
  exact sum_congr rfl fun c hc => by rw [hone c (hT hc)]

/-- The pattern `{1, 7}` at level `10` gives the matrix of type `E₆`. -/
theorem eq_exceptionalE6 {Z : Matrix (Fin 11) (Fin 11) ℂ} (hZ : IsModularInvariant 10 Z)
    (h7 : mult Z 1 7 = 1) (h : ∀ b, 1 < b → b < 12 → b ≠ 7 → mult Z 1 b = 0) :
    Z = exceptionalE6 := by
  have p4 : 0 < sn 12 4 := by
    simpa using sn_pos (n := 12) (a := 4) (by norm_num) (by norm_num)
  have e8 : sn 12 8 = sn 12 4 := by
    rw [show (8 : ℤ) = (12 : ℕ) - 4 by norm_num, sn_self_sub (by norm_num)]
  have hsq : ∀ a ∈ [4, 8], ∀ c < 12, a * a % 48 = c * c % 48 → c = 4 ∨ c = 8 := by decide
  -- the facts that hold for the transpose too
  have key : ∀ Y : Matrix (Fin 11) (Fin 11) ℂ, IsModularInvariant 10 Y → mult Y 1 7 = 1 →
      (∀ b, 1 < b → b < 12 → b ≠ 7 → mult Y 1 b = 0) →
      (∀ b ∈ [2, 3, 6, 9, 10], ∀ c : ℕ, 0 < c → c < 12 → mult Y c b = 0) ∧
        mult Y 4 4 + mult Y 8 4 = 2 := by
    intro Y hY h7 h
    have hsum : ∀ b : ℕ, 0 < b → b < 12 →
        ∑ c ∈ Ioo (0 : ℕ) 12, sn 12 c * mult Y c b = sn 12 b + sn 12 (7 * b) := by
      intro b hb₀ hb
      rw [vecMul_sn_eq hY rfl {1, 7} (by decide) (fun c hc hc' => by
        simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
        exact h c (by omega) hc.2 (by omega)) hb₀ hb, sum_pair (by norm_num)]
      simp [mult_one_one hY, h7]
    refine ⟨fun b hb c hc₀ hc => column_eq_zero hY (n := 12) ?_ hc₀ hc, ?_⟩
    · obtain ⟨hb0, hb12, hf, hs⟩ : 0 < b ∧ b < 12 ∧
          (fold 12 (7 * (b : ℤ)) = b ∨ fold 12 (7 * (b : ℤ)) + b = 12) ∧
            sgn 12 (7 * (b : ℤ)) = -1 := by
        revert b; decide
      rw [hsum b hb0 hb12, sn_eq (by norm_num) (7 * (b : ℤ)), hs]
      rcases hf with hf | hf
      · rw [hf]; simp
      · rw [show ((fold 12 (7 * (b : ℤ)) : ℕ) : ℤ) = (12 : ℕ) - (b : ℤ) by omega,
          sn_self_sub (by norm_num)]; simp
    · have e := hsum 4 (by norm_num) (by norm_num)
      rw [← sum_subset (show {4, 8} ⊆ Ioo 0 12 by decide) (fun c hc hc' => ?_),
        sum_pair (by norm_num)] at e
      · norm_num at e
        rw [show sn 12 28 = sn 12 4 by rw [sn_eq (by norm_num) 28,
          show fold 12 28 = 4 by decide, show sgn 12 28 = 1 by decide]; simp, e8] at e
        have h2 : ((mult Y 4 4 : ℝ) + mult Y 8 4) = 2 := mul_left_cancel₀ p4.ne' (by linarith)
        exact_mod_cast h2
      · simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
        by_contra hne
        exact hc' (hsq 4 (by simp) c hc.2 (mult_sq_modEq hY rfl c 4 hc.1 hc.2 (by norm_num)
          (by norm_num) fun h0 => hne (by simp [h0])).symm)
  obtain ⟨hcol, hs⟩ := key Z hZ h7 h
  obtain ⟨hrow, hs'⟩ := key Zᵀ (isModularInvariant_transpose hZ)
    (by rw [mult_transpose, apply_one_eq hZ rfl (by norm_num) (by norm_num), h7])
    (fun b hb₀ hb hb7 => by
      rw [mult_transpose, apply_one_eq hZ rfl (by omega) hb]; exact h b hb₀ hb hb7)
  simp only [mult_transpose] at hrow hs'
  -- the rows `4` and `8` against the column `2`
  have hpair : ∀ a ∈ [4, 8], mult Z a 4 = mult Z a 8 := by
    intro a hmem
    obtain ⟨ha₀, ha⟩ : 0 < a ∧ a < 12 := by revert a; decide
    have e := sum_sn_mul_mult hZ rfl a 2 ha₀ ha (by norm_num) (by norm_num)
    rw [sum_eq_zero fun c hc => by
        rw [hcol 2 (by simp) c (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2]; simp,
      ← sum_subset (show {4, 8} ⊆ Ioo 0 12 by decide) (fun c hc hc' => ?_),
      sum_pair (by norm_num)] at e
    · norm_num at e
      rw [e8, show sn 12 16 = -sn 12 4 by
        rw [sn_eq (by norm_num) 16, show fold 12 16 = 8 by decide,
          show sgn 12 16 = -1 by decide, ← e8]
        simp] at e
      have : (mult Z a 4 : ℝ) = mult Z a 8 := mul_left_cancel₀ p4.ne' (by linarith)
      exact_mod_cast this
    · simp only [mem_Ioo] at hc; simp only [mem_insert, mem_singleton] at hc'
      by_contra hne
      exact hc' (hsq a hmem c hc.2 (mult_sq_modEq hZ rfl a c ha₀ ha hc.1 hc.2
        fun h0 => hne (by simp [h0])))
  have h44 : ∀ a ∈ [4, 8], ∀ b ∈ [4, 8], mult Z a b = 1 := by
    have := hpair 4 (by simp); have := hpair 8 (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) b (rfl | rfl) <;> omega
  ext a b
  rw [← cast_mult hZ, exceptionalE6_apply]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  split_ifs with hab
  · have hdec : ∀ a b : Fin 11, (a : ℕ) + 1 ∉ [2, 3, 6, 9, 10] ∧
        ((a : ℕ) + 1) * (a + 1) % 48 = ((b : ℕ) + 1) * (b + 1) % 48 →
        ((a : ℕ) + 1 ∈ [4, 8] ∧ (b : ℕ) + 1 ∈ [4, 8]) ∨
        ((a : ℕ) + 1).Coprime 24 ∧ ∃ c ∈ [1, 7], fold 12 (((a : ℕ) + 1 : ℕ) : ℤ) = a + 1 ∧
          fold 12 ((((a : ℕ) + 1 : ℕ) : ℤ) * (c : ℕ)) = b + 1 ∧
          sgn 12 (((a : ℕ) + 1 : ℕ) : ℤ) = 1 ∧ sgn 12 ((((a : ℕ) + 1 : ℕ) : ℤ) * (c : ℕ)) = 1 := by
      decide
    rcases hdec a b hab with ⟨h1, h2⟩ | ⟨hcop, c, hcmem, e1, e2, e3, e4⟩
    · exact h44 _ h1 _ h2
    obtain ⟨hc₀, hc12⟩ : 0 < c ∧ c < 12 := by simp at hcmem; omega
    rw [galois_one hZ rfl hcop (by norm_num) hc₀ hc12 e1 e2 e3 e4]
    have hcc : c = 1 ∨ c = 7 := by simpa using hcmem
    rcases hcc with rfl | rfl
    exacts [mult_one_one hZ, h7]
  · by_contra hne
    have hmod := mult_sq_modEq hZ rfl (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
      hne
    exact hne (hrow _ (not_not.1 fun hmem => hab ⟨hmem, hmod⟩) _ (by omega) (by omega))

/-- The pattern `{1, 11, 19, 29}` at level `28` gives the matrix of type `E₈`. -/
theorem eq_exceptionalE8 {Z : Matrix (Fin 29) (Fin 29) ℂ} (hZ : IsModularInvariant 28 Z)
    (h11 : mult Z 1 11 = 1) (h19 : mult Z 1 19 = 1) (h29 : mult Z 1 29 = 1)
    (h : ∀ b, 1 < b → b < 30 → b ≠ 11 → b ≠ 19 → b ≠ 29 → mult Z 1 b = 0) :
    Z = exceptionalE8 := by
  have hrow : ∀ a b : ℕ, 0 < a → a < 30 → (a % 2 = 0 ∨ a % 3 = 0 ∨ a % 5 = 0) → 0 < b → b < 30 →
      mult Z a b = 0 := by
    intro a b ha₀ ha hdiv hb₀ hb
    refine row_eq_zero_of_sum hZ rfl {1, 11, 19, 29} (by decide) ?_ ha₀ ha ?_ hb₀ hb
    · intro d hd hd'
      simp only [mem_Ioo] at hd; simp only [mem_insert, mem_singleton] at hd'
      exact h d (by omega) hd.2 (by omega) (by omega) (by omega)
    have e29 := sn_sub_mul (n := 30) (a := 1) (by norm_num) a
    have e19 := sn_sub_mul (n := 30) (a := 11) (by norm_num) a
    norm_num at e29 e19
    simp [mult_one_one hZ, h11, h19, h29, e29, e19]
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
    · rw [(show Odd (a + 1) from Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
    · rw [(show Even (a + 1) from Nat.even_iff.2 (by omega)).neg_one_pow]
      obtain ⟨hf, hs⟩ : (fold 30 (11 * (a : ℤ)) = a ∨ fold 30 (11 * (a : ℤ)) + a = 30) ∧
          sgn 30 (11 * (a : ℤ)) = -1 := by
        have : ∀ a : ℕ, a < 30 → a % 2 = 1 → (a % 3 = 0 ∨ a % 5 = 0) →
            (fold 30 (11 * (a : ℤ)) = a ∨ fold 30 (11 * (a : ℤ)) + a = 30) ∧
              sgn 30 (11 * (a : ℤ)) = -1 := by decide
        exact this a ha ha2 (by omega)
      rw [sn_eq (by norm_num) (11 * (a : ℤ)), hs]
      rcases hf with hf | hf
      · rw [hf]; simp
      · rw [show ((fold 30 (11 * (a : ℤ)) : ℕ) : ℤ) = (30 : ℕ) - (a : ℤ) by omega,
          sn_self_sub (by norm_num)]; simp
  ext a b
  rw [← cast_mult hZ, exceptionalE8_apply]
  refine congrArg (Int.cast : ℤ → ℂ) ?_
  split_ifs with hab
  · have hdec : ∀ a b : Fin 29, ((a : ℕ) + 1).Coprime 30 ∧
        ((a : ℕ) + 1) * (a + 1) % 120 = ((b : ℕ) + 1) * (b + 1) % 120 →
        ((a : ℕ) + 1).Coprime 60 ∧ ∃ c ∈ [1, 11, 19, 29], fold 30 (((a : ℕ) + 1 : ℕ) : ℤ) = a + 1 ∧
          fold 30 ((((a : ℕ) + 1 : ℕ) : ℤ) * (c : ℕ)) = b + 1 ∧
          sgn 30 (((a : ℕ) + 1 : ℕ) : ℤ) = 1 ∧ sgn 30 ((((a : ℕ) + 1 : ℕ) : ℤ) * (c : ℕ)) = 1 := by
      decide
    obtain ⟨hcop, c, hcmem, e1, e2, e3, e4⟩ := hdec a b hab
    obtain ⟨hc₀, hc30⟩ : 0 < c ∧ c < 30 := by simp at hcmem; omega
    rw [galois_one hZ rfl hcop (by norm_num) hc₀ hc30 e1 e2 e3 e4]
    have hcc : c = 1 ∨ c = 11 ∨ c = 19 ∨ c = 29 := by simpa using hcmem
    rcases hcc with rfl | rfl | rfl | rfl
    exacts [mult_one_one hZ, h11, h19, h29]
  · by_contra hne
    have hmod := mult_sq_modEq hZ rfl (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
      hne
    have hdec : ∀ a < 30, ¬ a.Coprime 30 → a % 2 = 0 ∨ a % 3 = 0 ∨ a % 5 = 0 := by decide
    exact hne (hrow _ _ (by omega) (by omega)
      (hdec (a + 1) (by omega) fun hcop => hab ⟨hcop, hmod⟩) (by omega) (by omega))

end SharedLemmas.SlTwo

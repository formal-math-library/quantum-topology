/-
Irrational numbers between which the fold leads.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# The lengths of the long orbits

The fold leads from an ellipsoid with a long orbit a little shorter than an integer to one with a
long orbit a little longer. We choose irrational numbers that tend to infinity, with an integer
between each two of them, so that the sum of the relative distances from the integer is less than
a multiple of the logarithm of the quotient. The quotients tend to one.

## Main result

* `SeibergWitten.HeegaardPlug.exists_steps`: these numbers.
-/

open Filter Set Topology

namespace SeibergWitten.HeegaardPlug

/-- Numbers `N k` and slower ones `j k`, which grow only when `N k` is beyond the next bound. -/
private theorem exists_slow (B : ℕ → ℕ) {d : ℕ → ℕ → ℕ} (hd : ∀ i n, B i ≤ n → 0 < d i n) :
    ∃ N j : ℕ → ℕ, (∀ k, B (j k) ≤ N k) ∧ (∀ k, N (k + 1) = N k + 2 * d (j k) (N k)) ∧
      (∀ k, j (k + 1) = j k ∨ j (k + 1) = j k + 1) ∧ StrictMono N ∧ Tendsto j atTop atTop := by
  let f (p : ℕ × ℕ) : ℕ × ℕ :=
    (p.1 + 2 * d p.2 p.1, if B (p.2 + 1) ≤ p.1 then p.2 + 1 else p.2)
  let s (k : ℕ) : ℕ × ℕ := f^[k] (B 0, 0)
  have hs (k : ℕ) : s (k + 1) = f (s k) := Function.iterate_succ_apply' f k _
  have hB (k : ℕ) : B (s k).2 ≤ (s k).1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hs]
      dsimp only [f]
      split_ifs with h <;> omega
  have hN : StrictMono fun k => (s k).1 := strictMono_nat_of_lt_succ fun k => by
    have h := hd _ _ (hB k)
    rw [hs]
    dsimp only [f]
    omega
  have hj (k : ℕ) : (s k).2 ≤ (s (k + 1)).2 := by
    rw [hs]
    dsimp only [f]
    split_ifs <;> omega
  refine ⟨fun k => (s k).1, fun k => (s k).2, hB, fun k => congrArg Prod.fst (hs k), fun k => ?_,
    hN, tendsto_atTop_atTop_of_monotone (monotone_nat_of_le_succ hj) fun m => ?_⟩
  · simp only [hs k]
    dsimp only [f]
    split_ifs <;> simp
  · induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      by_contra! h
      have h1 := monotone_nat_of_le_succ hj (le_max_left k (B (m + 1)))
      have h2 := h (max k (B (m + 1)))
      have h3 := h (max k (B (m + 1)) + 1)
      have h4 := (le_max_right k (B (m + 1))).trans (hN.le_apply (x := max k (B (m + 1))))
      have h5 : (s (max k (B (m + 1)))).2 = m := by omega
      rw [hs] at h3
      dsimp only [f] at h3
      rw [h5, if_pos h4] at h3
      omega

/-- The logarithm of a quotient is not much less than the sum of the relative distances. -/
private theorem mul_one_sub_le_log {θ a b : ℝ} (hθ : θ < 1) (ha : a ∈ Icc 0 θ) (hb : b ∈ Icc 0 θ) :
    (a + b) * (1 - θ) ≤ Real.log ((1 + b) / (1 - a)) := by
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hb1 : 0 < 1 + b := by linarith [hb.1]
  refine (Real.one_sub_inv_le_log_of_pos (by positivity)).trans' ?_
  rw [inv_div, one_sub_div hb1.ne', le_div_iff₀ hb1]
  have h3 : (1 - θ) * (1 + b) ≤ 1 := by nlinarith [hb.1, hb.2]
  nlinarith [ha.1, hb.1]

/-- **Irrational numbers near multiples of integers**: `T k` is a little less than the integer `n k`
and `T (k + 1)` a little more, `T` tends to infinity, and the quotients tend to one. -/
theorem exists_steps {κ θ₀ : ℝ} (hκ : κ < 1) (hθ₀ : 0 < θ₀) :
    ∃ κ' < 1, ∀ n₀ : ℝ → ℕ, ∃ (T : ℕ → ℝ) (n : ℕ → ℕ) (θ a b : ℕ → ℝ),
      (∀ k, 6 < T k ∧ Irrational (T k)) ∧ Tendsto T atTop atTop ∧
      Tendsto (fun k => T (k + 1) / T k) atTop (𝓝 1) ∧ ∀ k, θ k ∈ Ioo 0 θ₀ ∧ n₀ (θ k) ≤ n k ∧
        a k ∈ Icc (θ k / 2) (θ k) ∧ b k ∈ Icc (θ k / 2) (θ k) ∧ n k * (1 - a k) = T k ∧
          n k * (1 + b k) = T (k + 1) ∧ κ * (a k + b k) ≤ κ' * Real.log (T (k + 1) / T k) := by
  set κ₁ := max κ (1 / 2) with hκ₁
  have hκ1 : κ₁ < 1 := max_lt hκ (by norm_num)
  have hκ0 : 1 / 2 ≤ κ₁ := le_max_right _ _
  set θ₁ := min (θ₀ / 2) ((1 - κ₁) / 5) with hθ₁
  have hθ0 : 0 < θ₁ := lt_min (by linarith) (by linarith)
  have hθ1 : θ₁ ≤ (1 - κ₁) / 5 := min_le_right _ _
  refine ⟨κ₁ / (1 - θ₁), by rw [div_lt_one (by linarith)]; linarith, fun n₀ => ?_⟩
  set t : ℕ → ℝ := fun i => θ₁ * (4 / 5) ^ i with ht
  have ht0 (i : ℕ) : 0 < t i := by positivity
  have ht1 (i : ℕ) : t i ≤ θ₁ :=
    mul_le_of_le_one_right hθ0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hbig {i n : ℕ} (h : max (n₀ (t i)) (⌈8 / t i⌉₊ + 10) ≤ n) : 10 < (n : ℝ) ∧ 8 ≤ t i * n := by
    have h1 : ((⌈8 / t i⌉₊ + 10 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans h)
    have h2 := Nat.le_ceil (8 / t i)
    have h3 : 0 < 8 / t i := div_pos (by norm_num) (ht0 i)
    push_cast at h1
    refine ⟨by linarith, ?_⟩
    rw [← div_le_iff₀' (ht0 i)]
    linarith
  obtain ⟨N, j, hB, hN, hj, hmono, hlim⟩ := exists_slow
    (fun i => max (n₀ (t i)) (⌈8 / t i⌉₊ + 10)) (d := fun i n => ⌈3 / 4 * t i * n⌉₊) fun i n h => by
      rw [Nat.ceil_pos]
      nlinarith [(hbig h).2]
  set d : ℕ → ℕ := fun k => ⌈3 / 4 * t (j k) * N k⌉₊ with hd
  replace hN (k : ℕ) : N (k + 1) = N k + 2 * d k := hN k
  have hd1 (k : ℕ) : 3 / 4 * t (j k) * N k ≤ d k := Nat.le_ceil _
  have hd2 (k : ℕ) : (d k : ℝ) < 3 / 4 * t (j k) * N k + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith [ht0 (j k)]) (Nat.cast_nonneg _))
  have hN2 (k : ℕ) : 8 ≤ t (j k) * N k := (hbig (hB k)).2
  have hN10 (k : ℕ) : 10 < (N k : ℝ) := (hbig (hB k)).1
  have hpos (k : ℕ) : 0 < (N k : ℝ) := by linarith [hN10 k]
  have hcast (k : ℕ) : (N (k + 1) : ℝ) = N k + 2 * d k := by rw [hN]; push_cast; ring
  obtain ⟨ε, hε, hε0, hε1⟩ : ∃ ε : ℝ, Irrational ε ∧ 0 < ε ∧ ε < 1 / 2 :=
    ⟨√2 / 4, by simpa using irrational_sqrt_two.div_natCast (m := 4) (by norm_num),
      by positivity, by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (zero_le_two (α := ℝ))]⟩
  set T : ℕ → ℝ := fun k => (N k + d k : ℕ) + ε with hT
  set a : ℕ → ℝ := fun k => (d k - ε) / N (k + 1) with ha
  set b : ℕ → ℝ := fun k => (d (k + 1) + ε) / N (k + 1) with hb
  have haI (k : ℕ) : a k ∈ Icc (t (j k) / 2) (t (j k)) := by
    constructor
    · rw [ha, le_div_iff₀ (hpos _), hcast]
      nlinarith [hd1 k, hd2 k, hN2 k, hpos k, ht1 (j k), ht0 (j k)]
    · rw [ha, div_le_iff₀ (hpos _), hcast]
      nlinarith [hd1 k, hd2 k, hN2 k, hpos k, ht0 (j k)]
  have hbI (k : ℕ) : b k ∈ Icc (t (j k) / 2) (t (j k)) := by
    have h1 : t (j (k + 1)) ∈ Icc (4 / 5 * t (j k)) (t (j k)) := by
      obtain h | h := hj k
      · rw [h]
        exact ⟨by linarith [ht0 (j k)], le_rfl⟩
      · rw [h]
        simp only [ht, pow_succ]
        constructor <;> nlinarith [ht0 (j k)]
    constructor
    · rw [hb, le_div_iff₀ (hpos _)]
      nlinarith [hd1 (k + 1), hd2 (k + 1), hN2 (k + 1), hpos (k + 1), h1.1, ht0 (j k)]
    · rw [hb, div_le_iff₀ (hpos _)]
      nlinarith [hd1 (k + 1), hd2 (k + 1), hN2 (k + 1), hpos (k + 1), h1.2]
  have hTa (k : ℕ) : N (k + 1) * (1 - a k) = T k := by
    rw [ha, mul_sub, mul_div_cancel₀ _ (hpos _).ne', hcast, hT]
    push_cast
    ring
  have hTb (k : ℕ) : N (k + 1) * (1 + b k) = T (k + 1) := by
    rw [hb, mul_add, mul_div_cancel₀ _ (hpos _).ne', mul_one, hT]
    push_cast
    ring
  have hquot (k : ℕ) : T (k + 1) / T k = (1 + b k) / (1 - a k) := by
    rw [← hTb, ← hTa k, mul_div_mul_left _ _ (hpos _).ne']
  refine ⟨T, fun k => N (k + 1), fun k => t (j k), a, b, fun k => ⟨?_, hε.natCast_add _⟩, ?_, ?_,
    fun k => ⟨⟨ht0 _, (ht1 _).trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩,
      ((le_max_left _ _).trans (hB k)).trans (hmono.monotone k.le_succ), haI k, hbI k, hTa k, hTb k,
      ?_⟩⟩
  · have h1 : (0 : ℝ) ≤ d k := Nat.cast_nonneg _
    rw [hT]
    push_cast
    linarith [hN10 k]
  · refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
    change (N k : ℝ) ≤ (N k + d k : ℕ) + ε
    push_cast
    linarith [(Nat.cast_nonneg (d k) : (0 : ℝ) ≤ d k)]
  · have h1 : Tendsto (fun k => t (j k)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num)
        (by norm_num)).const_mul θ₁
      rw [mul_zero] at h
      exact h.comp hlim
    have h2 : Tendsto a atTop (𝓝 0) := squeeze_zero (fun k => by linarith [(haI k).1, ht0 (j k)])
      (fun k => (haI k).2) h1
    have h3 : Tendsto b atTop (𝓝 0) := squeeze_zero (fun k => by linarith [(hbI k).1, ht0 (j k)])
      (fun k => (hbI k).2) h1
    have h4 := (h3.const_add 1).div (h2.const_sub 1) (by norm_num)
    rw [add_zero, sub_zero, div_one] at h4
    exact h4.congr fun k => (hquot k).symm
  · have h1 := mul_one_sub_le_log (by linarith)
      ⟨by linarith [(haI k).1, ht0 (j k)], (haI k).2.trans (ht1 _)⟩
      ⟨by linarith [(hbI k).1, ht0 (j k)], (hbI k).2.trans (ht1 _)⟩
    have h2 : 0 ≤ a k + b k := by linarith [(haI k).1, (hbI k).1, ht0 (j k)]
    rw [hquot, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc κ * (a k + b k) * (1 - θ₁) ≤ κ₁ * (a k + b k) * (1 - θ₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)
            (by linarith)
      _ = κ₁ * ((a k + b k) * (1 - θ₁)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

end SeibergWitten.HeegaardPlug

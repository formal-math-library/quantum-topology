import Canon.Lemmas.Quantum.Sampling.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Two estimates from independent trials

Independent trials `t` of a finite index type, the trial `t` being `true` with probability `p t`,
give a string `b` of outcomes with probability `∏ t, if b t then p t else 1 - p t`. For a set `S`
of trials, the second moment of the number of `true` outcomes in `S` about its mean is
`∑ s ∈ S, p s * (1 - p s)` (`sum_prod_bernoulli_pi_mul_sq`), so that this number is at least
`ε |S|` away from its mean with probability at most `1 / (4 |S| ε ^ 2)`
(`sum_prod_bernoulli_pi_far_le`).

The main result, `sum_mul_prod_two_parts_ge`, is about `2 T` independent bits, each of the first
`T` being `false` with probability `(1 + x₁) / 2` and each of the last `T` with probability
`(1 + x₂) / 2`: with probability at least `1 - 1 / (2 T ε ^ 2)` the frequencies of `false` in
the two halves give `x₁` and `x₂` to within `2 ε`. This is how the real and the imaginary part of
a matrix entry are read off the outcomes of repeated Hadamard tests.
-/

namespace Quantum

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probabilities of the strings of outcomes of independent trials, the trial `t` being
`true` with probability `p t`, add up to `1`. -/
theorem sum_prod_bernoulli_pi (p : ι → ℝ) :
    (∑ b : ι → Bool, ∏ t, if b t then p t else 1 - p t) = 1 := by
  rw [sum_prod_apply_bool fun t c => if c then p t else 1 - p t]
  simp

/-- The deviations of two different independent trials from their means are uncorrelated. -/
theorem sum_prod_bernoulli_pi_mul_mul_of_ne (p : ι → ℝ) {s u : ι} (hsu : s ≠ u) :
    (∑ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (((if b s then 1 else 0) - p s) * ((if b u then 1 else 0) - p u))) = 0 := by
  have h : ∀ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (((if b s then 1 else 0) - p s) * ((if b u then 1 else 0) - p u)) =
      ∏ t, (if b t then p t else 1 - p t) *
        ((if t = s then (if b t then 1 else 0) - p t else 1) *
          (if t = u then (if b t then 1 else 0) - p t else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
      if_pos (Finset.mem_univ s), if_pos (Finset.mem_univ u)]
  rw [Finset.sum_congr rfl fun b _ => h b, sum_prod_apply_bool fun t c =>
    (if c then p t else 1 - p t) * ((if t = s then (if c then 1 else 0) - p t else 1) *
      (if t = u then (if c then 1 else 0) - p t else 1))]
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [if_true, if_neg hsu, Bool.false_eq_true, if_false]
  ring

/-- The variance of the trial `s` is `p s * (1 - p s)`. -/
theorem sum_prod_bernoulli_pi_mul_sq_apply (p : ι → ℝ) (s : ι) :
    (∑ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (((if b s then 1 else 0) - p s) * ((if b s then 1 else 0) - p s))) = p s * (1 - p s) := by
  have h : ∀ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (((if b s then 1 else 0) - p s) * ((if b s then 1 else 0) - p s)) =
      ∏ t, (if b t then p t else 1 - p t) *
        (if t = s then ((if b t then 1 else 0) - p t) * ((if b t then 1 else 0) - p t)
          else 1) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ s)]
  rw [Finset.sum_congr rfl fun b _ => h b, sum_prod_apply_bool fun t c =>
    (if c then p t else 1 - p t) *
      (if t = s then ((if c then 1 else 0) - p t) * ((if c then 1 else 0) - p t) else 1)]
  have h2 : ∀ t : ι, ((if true = true then p t else 1 - p t) *
      (if t = s then ((if true = true then 1 else 0) - p t) * ((if true = true then 1 else 0) - p t)
        else 1) + (if false = true then p t else 1 - p t) *
      (if t = s then ((if false = true then 1 else 0) - p t) *
        ((if false = true then 1 else 0) - p t) else 1)) =
      if t = s then p t * (1 - p t) else 1 := by
    intro t
    by_cases hts : t = s
    · simp only [hts, if_true, Bool.false_eq_true, if_false]
      ring
    · simp [hts]
  rw [Finset.prod_congr rfl fun t _ => h2 t, Finset.prod_ite_eq', if_pos (Finset.mem_univ s)]

/-- The second moment of the number of `true` outcomes among the independent trials of a set `S`
about its mean is the sum of the variances `p s * (1 - p s)` of the trials of `S`. -/
theorem sum_prod_bernoulli_pi_mul_sq (p : ι → ℝ) (S : Finset ι) :
    (∑ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (∑ s ∈ S, ((if b s then 1 else 0) - p s)) ^ 2) = ∑ s ∈ S, p s * (1 - p s) := by
  have h2 : ∀ b : ι → Bool, (∏ t, if b t then p t else 1 - p t) *
      (∑ s ∈ S, ((if b s then 1 else 0) - p s)) ^ 2 =
      ∑ s ∈ S, ∑ u ∈ S, (∏ t, if b t then p t else 1 - p t) *
        (((if b s then 1 else 0) - p s) * ((if b u then 1 else 0) - p u)) := by
    intro b
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem s hs
    fun u _ hus => sum_prod_bernoulli_pi_mul_mul_of_ne p (Ne.symm hus)]
  exact sum_prod_bernoulli_pi_mul_sq_apply p s

/-- **Chebyshev's inequality for a set of independent trials.** Let the trial `t` be `true` with
probability `p t`. The probability that the number of `true` outcomes among the trials of a
nonempty set `S` is at least `ε |S|` away from its mean is at most `1 / (4 |S| ε ^ 2)`. -/
theorem sum_prod_bernoulli_pi_far_le (p : ι → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (S : Finset ι) (hS : 0 < S.card) {ε : ℝ} (hε : 0 < ε) :
    (∑ b : ι → Bool,
      if ε * S.card ≤ |∑ s ∈ S, ((if b s then 1 else 0) - p s)| then
        ∏ t, (if b t then p t else 1 - p t) else 0) ≤ 1 / (4 * S.card * ε ^ 2) := by
  have hT' : (0 : ℝ) < S.card := Nat.cast_pos.2 hS
  have hεT : 0 < ε * S.card := mul_pos hε hT'
  have hw : ∀ b : ι → Bool, 0 ≤ ∏ t, (if b t then p t else 1 - p t) := fun b =>
    Finset.prod_nonneg fun t _ => by
      have := hp0 t
      have := hp1 t
      split_ifs <;> linarith
  have hterm : ∀ b : ι → Bool,
      (if ε * S.card ≤ |∑ s ∈ S, ((if b s then 1 else 0) - p s)| then
        ∏ t, (if b t then p t else 1 - p t) else 0) ≤
      ((∏ t, if b t then p t else 1 - p t) *
        (∑ s ∈ S, ((if b s then 1 else 0) - p s)) ^ 2) / (ε * S.card) ^ 2 := by
    intro b
    rw [le_div_iff₀ (by positivity)]
    split_ifs with hb
    · apply mul_le_mul_of_nonneg_left _ (hw b)
      calc (ε * S.card) ^ 2 ≤ |∑ s ∈ S, ((if b s then 1 else 0) - p s)| ^ 2 :=
            pow_le_pow_left₀ hεT.le hb 2
        _ = (∑ s ∈ S, ((if b s then 1 else 0) - p s)) ^ 2 := sq_abs _
    · rw [zero_mul]
      exact mul_nonneg (hw b) (sq_nonneg _)
  have hvar : ∑ s ∈ S, p s * (1 - p s) ≤ S.card * (1 / 4) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg (2 * p s - 1)]
  calc (∑ b : ι → Bool,
        if ε * S.card ≤ |∑ s ∈ S, ((if b s then 1 else 0) - p s)| then
          ∏ t, (if b t then p t else 1 - p t) else 0)
      ≤ ∑ b : ι → Bool, ((∏ t, if b t then p t else 1 - p t) *
          (∑ s ∈ S, ((if b s then 1 else 0) - p s)) ^ 2) / (ε * S.card) ^ 2 :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ s ∈ S, p s * (1 - p s)) / (ε * S.card) ^ 2 := by
        rw [← Finset.sum_div, sum_prod_bernoulli_pi_mul_sq]
    _ ≤ S.card * (1 / 4) / (ε * S.card) ^ 2 :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = 1 / (4 * S.card * ε ^ 2) := by
        field_simp

end Pi

/-- **Two estimates from independent bits.** Let `2 T` bits be independent, each of the first
`T` being `false` with probability `(1 + x₁) / 2` and each of the last `T` with probability
`(1 + x₂) / 2`, where `|x₁| ≤ 1` and `|x₂| ≤ 1`. Let `Fb ≥ 0` take the value `1` at every string
`b` in which the frequencies `c₁ / T` and `c₂ / T` of `false` in the two halves give `x₁` and
`x₂` to within `2 ε`, that is `|2 c₁ / T - 1 - x₁| < 2 ε` and `|2 c₂ / T - 1 - x₂| < 2 ε`. Then
the mean of `Fb` is at least `1 - 1 / (2 T ε ^ 2)`. -/
theorem sum_mul_prod_two_parts_ge {T : ℕ} (hT : 0 < T) {x₁ x₂ ε : ℝ} (hx₁ : |x₁| ≤ 1)
    (hx₂ : |x₂| ≤ 1) (hε : 0 < ε) (Fb : (Fin (2 * T) → Bool) → ℝ) (hFb0 : ∀ b, 0 ≤ Fb b)
    (hFb : ∀ b,
      |(2 * ((Finset.univ.filter fun t : Fin (2 * T) => (t : ℕ) < T ∧ b t = false).card : ℝ) / T
        - 1) - x₁| < 2 * ε →
      |(2 * ((Finset.univ.filter fun t : Fin (2 * T) => T ≤ (t : ℕ) ∧ b t = false).card : ℝ) / T
        - 1) - x₂| < 2 * ε → Fb b = 1) :
    1 - 1 / (2 * T * ε ^ 2) ≤
      ∑ b : Fin (2 * T) → Bool, Fb b *
        ∏ t : Fin (2 * T),
          (1 + (if b t then -1 else 1) * (if (t : ℕ) < T then x₁ else x₂)) / 2 := by
  classical
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  obtain ⟨h₁l, h₁u⟩ := abs_le.1 hx₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.1 hx₂
  -- the probability of `true`
  set q : Fin (2 * T) → ℝ := fun t => (1 - (if (t : ℕ) < T then x₁ else x₂)) / 2 with hq
  have hq0 : ∀ t, 0 ≤ q t := fun t => by
    simp only [hq]
    split_ifs <;> linarith
  have hq1 : ∀ t, q t ≤ 1 := fun t => by
    simp only [hq]
    split_ifs <;> linarith
  have hW : ∀ b : Fin (2 * T) → Bool,
      ∏ t : Fin (2 * T), (1 + (if b t then -1 else 1) * (if (t : ℕ) < T then x₁ else x₂)) / 2 =
        ∏ t, if b t then q t else 1 - q t := fun b =>
    Finset.prod_congr rfl fun t _ => by
      simp only [hq]
      cases b t
      · simp only [Bool.false_eq_true, if_false]
        ring
      · simp only [if_true]
        ring
  have hW0 : ∀ b : Fin (2 * T) → Bool, 0 ≤ ∏ t, (if b t then q t else 1 - q t) := fun b =>
    Finset.prod_nonneg fun t _ => by
      have := hq0 t
      have := hq1 t
      split_ifs <;> linarith
  -- the two halves
  set S₁ : Finset (Fin (2 * T)) := Finset.univ.filter fun t => (t : ℕ) < T with hS₁
  set S₂ : Finset (Fin (2 * T)) := Finset.univ.filter fun t => T ≤ (t : ℕ) with hS₂
  have hc₁ : S₁.card = T := by
    have h := Fin.card_filter_val_lt (n := 2 * T) (m := T)
    rw [min_eq_right (by omega)] at h
    exact h
  have hc₂ : S₂.card = T := by
    have h : S₂ = Finset.univ \ S₁ := by
      ext t
      simp [hS₁, hS₂]
    rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), hc₁, Finset.card_univ,
      Fintype.card_fin]
    omega
  -- the deviation of a half in terms of its number of bits `false`
  have hdev : ∀ (S : Finset (Fin (2 * T))) (x : ℝ) (b : Fin (2 * T) → Bool), S.card = T →
      (∀ s ∈ S, q s = (1 - x) / 2) →
      ∑ s ∈ S, ((if b s then 1 else 0) - q s) =
        -((T : ℝ) / 2) * ((2 * ((S.filter fun t => b t = false).card : ℝ) / T - 1) - x) := by
    intro S x b hc hqS
    have h1 : ∑ s ∈ S, ((if b s then (1 : ℝ) else 0) - q s) =
        ((S.filter fun t => b t = true).card : ℝ) - T * ((1 - x) / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hqS, Finset.sum_const, hc, nsmul_eq_mul,
        Finset.natCast_card_filter]
    have h2 : (S.filter fun t => b t = true).card + (S.filter fun t => b t = false).card = T := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun t => b t = true)
      have e : (S.filter fun t => ¬ b t = true) = S.filter fun t => b t = false :=
        Finset.filter_congr fun t _ => by simp
      rw [e, hc] at h
      exact h
    have h3 : ((S.filter fun t => b t = true).card : ℝ) =
        T - ((S.filter fun t => b t = false).card : ℝ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h2
    rw [h1, h3]
    field_simp
    ring
  have hgood : ∀ (S : Finset (Fin (2 * T))) (x : ℝ) (b : Fin (2 * T) → Bool), S.card = T →
      (∀ s ∈ S, q s = (1 - x) / 2) →
      ¬ ε * S.card ≤ |∑ s ∈ S, ((if b s then 1 else 0) - q s)| →
      |(2 * ((S.filter fun t => b t = false).card : ℝ) / T - 1) - x| < 2 * ε := by
    intro S x b hc hqS hnot
    rw [hdev S x b hc hqS, hc, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < T / 2),
      not_le] at hnot
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ T / 2)
    nlinarith
  have hq₁ : ∀ s ∈ S₁, q s = (1 - x₁) / 2 := fun s hs => by
    simp only [hq, if_pos (Finset.mem_filter.1 hs).2]
  have hq₂ : ∀ s ∈ S₂, q s = (1 - x₂) / 2 := fun s hs => by
    simp only [hq, if_neg (not_lt.2 (Finset.mem_filter.1 hs).2)]
  have hf₁ : ∀ b : Fin (2 * T) → Bool, (S₁.filter fun t => b t = false) =
      Finset.univ.filter fun t : Fin (2 * T) => (t : ℕ) < T ∧ b t = false := fun b => by
    rw [hS₁, Finset.filter_filter]
  have hf₂ : ∀ b : Fin (2 * T) → Bool, (S₂.filter fun t => b t = false) =
      Finset.univ.filter fun t : Fin (2 * T) => T ≤ (t : ℕ) ∧ b t = false := fun b => by
    rw [hS₂, Finset.filter_filter]
  -- the value of `Fb` is at least one minus the indicators of the two bad events
  have hkey : ∀ b : Fin (2 * T) → Bool,
      (∏ t, if b t then q t else 1 - q t) -
        (if ε * S₁.card ≤ |∑ s ∈ S₁, ((if b s then 1 else 0) - q s)| then
          ∏ t, (if b t then q t else 1 - q t) else 0) -
        (if ε * S₂.card ≤ |∑ s ∈ S₂, ((if b s then 1 else 0) - q s)| then
          ∏ t, (if b t then q t else 1 - q t) else 0) ≤
      Fb b * ∏ t, (if b t then q t else 1 - q t) := by
    intro b
    have h0 := mul_nonneg (hFb0 b) (hW0 b)
    have hw := hW0 b
    by_cases hb₁ : ε * S₁.card ≤ |∑ s ∈ S₁, ((if b s then 1 else 0) - q s)|
    · rw [if_pos hb₁]
      split_ifs <;> linarith
    · by_cases hb₂ : ε * S₂.card ≤ |∑ s ∈ S₂, ((if b s then 1 else 0) - q s)|
      · rw [if_neg hb₁, if_pos hb₂]
        linarith
      · have hg₁ := hgood S₁ x₁ b hc₁ hq₁ hb₁
        have hg₂ := hgood S₂ x₂ b hc₂ hq₂ hb₂
        rw [hf₁] at hg₁
        rw [hf₂] at hg₂
        rw [if_neg hb₁, if_neg hb₂, hFb b hg₁ hg₂]
        linarith
  have hch₁ := sum_prod_bernoulli_pi_far_le q hq0 hq1 S₁ (by omega) hε
  have hch₂ := sum_prod_bernoulli_pi_far_le q hq0 hq1 S₂ (by omega) hε
  rw [hc₁] at hch₁
  rw [hc₂] at hch₂
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hkey b
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_prod_bernoulli_pi, hc₁, hc₂] at hsum
  rw [Finset.sum_congr rfl fun b _ => by rw [hW b]]
  have hsplit : 1 / (2 * (T : ℝ) * ε ^ 2) = 1 / (4 * T * ε ^ 2) + 1 / (4 * T * ε ^ 2) := by
    field_simp
    ring
  rw [hsplit]
  linarith

end Quantum

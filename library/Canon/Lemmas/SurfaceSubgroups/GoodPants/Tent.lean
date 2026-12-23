import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt

/-!
# Boxes measured by tents

The translates of a periodic tent by the multiples of its half width sum to one.  So if the sums
of the weights of finitely many points of the torus against the translates of one product of
tents are nearly independent of the translation, boxes much larger than the tents carry weights
nearly proportional to their size.  No measure on the torus is needed.

## Main results

* `Hyperbolic.GoodPants.sum_tentPer`: the partition of unity.
* `Hyperbolic.GoodPants.box_le_of_tents`, `Hyperbolic.GoodPants.le_box_of_tents`: the boxes.
-/

open Finset

noncomputable section

namespace Hyperbolic.GoodPants

/-- The tent of half width one about zero. -/
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- The periodic tent of half width `1 / Q` about the integers. -/
def tentPer (Q : ℕ) (x : ℝ) : ℝ := tent (Q * (x - round x))

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

theorem tent_le_one (x : ℝ) : tent x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg x])

theorem tent_eq_zero {x : ℝ} (h : 1 ≤ |x|) : tent x = 0 := max_eq_left (by linarith)

theorem abs_lt_one_of_tent_ne_zero {x : ℝ} (h : tent x ≠ 0) : |x| < 1 :=
  lt_of_not_ge fun h' => h (tent_eq_zero h')

/-- The tent is one-Lipschitz. -/
theorem abs_tent_sub_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max 0 (1 - |x|) 0 (1 - |y|)).trans ?_
  rw [sub_zero, abs_zero, max_eq_right (abs_nonneg _),
    show 1 - |x| - (1 - |y|) = -(|x| - |y|) by ring, abs_neg]
  exact abs_abs_sub_abs_le_abs_sub x y

theorem tentPer_nonneg (Q : ℕ) (x : ℝ) : 0 ≤ tentPer Q x := tent_nonneg _

/-- The periodic tent has period one. -/
theorem tentPer_add_intCast (Q : ℕ) (x : ℝ) (a : ℤ) : tentPer Q (x + a) = tentPer Q x := by
  rw [tentPer, tentPer, round_add_intCast]
  push_cast
  ring_nf

/-- Every translate of the tent lies below the periodic tent. -/
theorem tent_le_tentPer (Q : ℕ) (x : ℝ) (a : ℤ) : tent (Q * (x + a)) ≤ tentPer Q x := by
  have h := round_le x (-a)
  push_cast at h
  rw [sub_neg_eq_add] at h
  refine max_le_max le_rfl ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q)
  linarith

/-- Near the right integer the periodic tent is the tent. -/
theorem tentPer_eq_tent {Q : ℕ} (hQ : 2 ≤ Q) {x : ℝ} {a : ℤ} (h : |x + a| ≤ 1 - 1 / (Q : ℝ)) :
    tentPer Q x = tent (Q * (x + a)) := by
  by_cases hr : round x = -a
  · rw [tentPer, hr]; push_cast; ring_nf
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hne : (1 : ℝ) ≤ |((round x + a : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun h => hr (by omega)
  have h1 : (1 : ℝ) / Q ≤ |x - round x| := by
    have := abs_sub_abs_le_abs_sub ((round x + a : ℤ) : ℝ) (x + a)
    rw [show ((round x + a : ℤ) : ℝ) - (x + a) = -(x - round x) by push_cast; ring, abs_neg]
      at this
    linarith
  have h2 : |x - round x| ≤ |x + a| := by
    simpa using round_le x (-a)
  have h3 : ∀ y : ℝ, (1 : ℝ) / Q ≤ |y| → tent (Q * y) = 0 := fun y hy => tent_eq_zero (by
    rw [abs_mul, Nat.abs_cast]
    rw [div_le_iff₀ (by linarith)] at hy
    linarith)
  rw [tentPer, h3 _ h1, h3 _ (h1.trans h2)]

/-- The periodic tent is supported near the integers. -/
theorem exists_of_tentPer_ne_zero {Q : ℕ} {x : ℝ} (h : tentPer Q x ≠ 0) :
    ∃ a : ℤ, |(Q : ℝ) * (x + a)| < 1 := by
  refine ⟨-round x, ?_⟩
  have := abs_lt_one_of_tent_ne_zero h
  push_cast
  rwa [← sub_eq_add_neg]

/-- Two consecutive tents sum to one. -/
theorem tent_add_tent {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : tent y + tent (y - 1) = 1 := by
  rw [tent, tent, abs_of_nonneg h0, abs_of_nonpos (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- Moving by one step permutes the translates of a periodic tent. -/
theorem sum_tentPer_step {Q : ℕ} (hQ : 0 < Q) (x : ℝ) :
    ∑ i ∈ range Q, tentPer Q (x + 1 / Q - i / Q) = ∑ i ∈ range Q, tentPer Q (x - i / Q) := by
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  set f : ℕ → ℝ := fun i => tentPer Q (x + 1 / Q - i / Q) with hf
  have hends : f Q = f 0 := by
    simp only [hf, Nat.cast_zero, zero_div, sub_zero, div_self hQ']
    simpa [sub_eq_add_neg] using tentPer_add_intCast Q (x + 1 / Q) (-1)
  have h := (sum_range_succ f Q).symm.trans (sum_range_succ' f Q)
  rw [hends, add_left_inj] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  simp only [hf]
  push_cast
  ring_nf

/-- **The translates of a periodic tent form a partition of unity.** -/
theorem sum_tentPer {Q : ℕ} (hQ : 2 ≤ Q) (x : ℝ) :
    ∑ i ∈ range Q, tentPer Q (x - i / Q) = 1 := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (Q : ℝ) ≠ 0 := by linarith
  have hshift : ∀ (n : ℤ) (y : ℝ), ∑ i ∈ range Q, tentPer Q (y + n / Q - i / Q) =
      ∑ i ∈ range Q, tentPer Q (y - i / Q) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      push_cast at ih ⊢
      rw [add_div, ← add_assoc, sum_tentPer_step (by omega), ih]
    | pred n ih =>
      intro y
      push_cast at ih ⊢
      rw [← ih y, ← sum_tentPer_step (by omega : 0 < Q) (y + (-↑n - 1) / Q)]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      field_simp
      ring
  set f := Int.fract ((Q : ℝ) * x) with hf
  have hf0 := Int.fract_nonneg ((Q : ℝ) * x)
  have hf1 := Int.fract_lt_one ((Q : ℝ) * x)
  rw [← hf] at hf0 hf1
  have hx : x = f / Q + (⌊(Q : ℝ) * x⌋ : ℝ) / Q := by
    rw [hf, Int.fract]; field_simp; ring
  rw [hx, hshift]
  have hlast : ∀ i ∈ range Q, i ≠ 0 ∧ i ≠ 1 → tentPer Q (f / Q - i / Q) = 0 := by
    rintro i hi ⟨h0, h1⟩
    have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have hiQ : (i : ℝ) + 1 ≤ Q := by exact_mod_cast mem_range.1 hi
    have e : (Q : ℝ) * (f / Q - i / Q + 1) = f - i + Q := by field_simp
    rw [tentPer_eq_tent hQ (a := 1) ?_, Int.cast_one, e]
    · exact tent_eq_zero (by rw [abs_of_nonneg] <;> linarith)
    · rw [Int.cast_one, show f / (Q : ℝ) - i / Q + 1 = (f - i + Q) / Q by field_simp,
        show 1 - 1 / (Q : ℝ) = ((Q : ℝ) - 1) / Q by field_simp, abs_div, Nat.abs_cast,
        abs_of_nonneg (by linarith), div_le_div_iff_of_pos_right (by linarith)]
      linarith
  have hnear : ∀ y : ℝ, |y| ≤ 1 → tentPer Q (y / Q) = tent y := fun y hy => by
    rw [tentPer_eq_tent hQ (a := 0) ?_]
    · congr 1; push_cast; field_simp; ring
    · rw [Int.cast_zero, add_zero, abs_div, Nat.abs_cast,
        show 1 - 1 / (Q : ℝ) = ((Q : ℝ) - 1) / Q by field_simp,
        div_le_div_iff_of_pos_right (by linarith)]
      linarith
  rw [sum_eq_add_of_mem (a := 0) (b := 1) (mem_range.2 (by omega)) (mem_range.2 (by omega))
    zero_ne_one (fun i hi h => hlast i hi h)]
  rw [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one, ← sub_div, hnear f (by
    rw [abs_of_nonneg hf0]; linarith), hnear (f - 1) (by rw [abs_of_nonpos] <;> linarith)]
  exact tent_add_tent hf0 hf1.le

/-- The translates that meet an interval sum to at least one on it. -/
theorem one_le_sum_tentPer {Q K : ℕ} (hQ : 0 < Q) {x a : ℝ}
    (hx : ∃ k : ℤ, x + k ∈ Set.Icc a (a + K / Q)) :
    1 ≤ ∑ i ∈ range (K + 3), tentPer Q (x - a - ((i : ℝ) - 1) / Q) := by
  obtain ⟨k, hk1, hk2⟩ := hx
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set y := (Q : ℝ) * (x + k - a) + 1 with hy
  have hy1 : 1 ≤ y := by nlinarith
  have hyK : y ≤ K + 1 := by
    have h : (Q : ℝ) * (x + k - a) ≤ Q * (K / Q) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ'.le
    rw [mul_div_cancel₀ _ hQ'.ne'] at h
    linarith
  set i₀ := ⌊y⌋₊ with hi₀
  have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ y)
  have hfl' := Nat.lt_floor_add_one y
  rw [← hi₀] at hfl hfl'
  have hiK : i₀ < K + 2 := by
    have : (i₀ : ℝ) < K + 2 := by linarith
    exact_mod_cast this
  have e : ∀ i : ℕ, tent (y - i) ≤ tentPer Q (x - a - ((i : ℝ) - 1) / Q) := fun i => by
    refine le_trans (le_of_eq (congrArg tent ?_)) (tent_le_tentPer Q _ k)
    rw [hy]; field_simp; ring
  calc (1 : ℝ) = tent (y - i₀) + tent (y - i₀ - 1) :=
        (tent_add_tent (by linarith) (by linarith)).symm
    _ ≤ ∑ i ∈ ({i₀, i₀ + 1} : Finset ℕ), tentPer Q (x - a - ((i : ℝ) - 1) / Q) := by
      rw [sum_pair (by omega)]
      refine add_le_add (e i₀) (le_trans (le_of_eq ?_) (e (i₀ + 1)))
      push_cast; ring_nf
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact mem_range.2 (by omega)) fun i _ _ => tentPer_nonneg _ _

/-- The translates strictly inside an interval sum to at most one and vanish off it. -/
theorem sum_tentPer_Ico_le {Q K : ℕ} (hQ : 2 ≤ Q) (hK : K ≤ Q) (x a : ℝ) :
    ∑ i ∈ Ico 1 K, tentPer Q (x - a - i / Q) ≤ 1 ∧
      (∑ i ∈ Ico 1 K, tentPer Q (x - a - i / Q) ≠ 0 →
        ∃ k : ℤ, x + k ∈ Set.Ioo a (a + K / Q)) := by
  refine ⟨(sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (by
    simp only [mem_Ico] at hi; omega)) fun i _ _ => tentPer_nonneg _ _).trans
    (sum_tentPer hQ (x - a)).le, fun h => ?_⟩
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, hk⟩ := exists_of_tentPer_ne_zero hne
  rw [mem_Ico] at hi
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi.2
  have hQ' : (0 : ℝ) < Q := by positivity
  rw [show (Q : ℝ) * (x - a - i / Q + k) = Q * (x + k - a) - i by field_simp; ring, abs_lt] at hk
  refine ⟨k, ?_, ?_⟩
  · nlinarith
  · have h3 : x + k - a < (K : ℝ) / Q := by rw [lt_div_iff₀ hQ']; linarith
    linarith

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ) (q : ι → ℝ × ℝ) {n m K : ℕ} {P E : ℝ}

/-- The sum against the translate of the product of tents by `(a, b)`. -/
def tentSum (Q₁ Q₂ : ℕ) (a b : ℝ) : ℝ :=
  ∑ x ∈ s, w x * (tentPer Q₁ ((q x).1 - a) * tentPer Q₂ ((q x).2 - b))

/-- Many translates at once. -/
theorem sum_sum_tentSum (Q₁ Q₂ : ℕ) (I J : Finset ℕ) (a b : ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, tentSum s w q Q₁ Q₂ (a i) (b j) =
      ∑ x ∈ s, w x * ((∑ i ∈ I, tentPer Q₁ ((q x).1 - a i)) *
        ∑ j ∈ J, tentPer Q₂ ((q x).2 - b j)) := by
  simp only [tentSum]
  rw [sum_congr rfl fun i _ => sum_comm (s := J) (t := s), sum_comm (s := I) (t := s)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- The total weight is the sum over all translates. -/
theorem abs_total_sub_le {Q₁ Q₂ : ℕ} (h₁ : 2 ≤ Q₁) (h₂ : 2 ≤ Q₂)
    (h : ∀ a b, |tentSum s w q Q₁ Q₂ a b - P| ≤ E) :
    |∑ x ∈ s, w x - Q₁ * Q₂ * P| ≤ Q₁ * Q₂ * E := by
  have e : ∑ i ∈ range Q₁, ∑ j ∈ range Q₂, tentSum s w q Q₁ Q₂ ((i : ℝ) / Q₁) ((j : ℝ) / Q₂) =
      ∑ x ∈ s, w x := by
    rw [sum_sum_tentSum]
    exact sum_congr rfl fun x _ => by rw [sum_tentPer h₁, sum_tentPer h₂, one_mul, mul_one]
  rw [← e, show (Q₁ : ℝ) * Q₂ * P = ∑ _i ∈ range Q₁, ∑ _j ∈ range Q₂, P by
    simp [mul_assoc], ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (Q₁ : ℝ) * Q₂ * E = ∑ _i ∈ range Q₁, ∑ _j ∈ range Q₂, E by simp [mul_assoc]]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h _ _)

open Classical in
/-- A closed box carries at most the translates that meet it. -/
theorem box_le_of_tents (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    (h : ∀ a b, tentSum s w q (n * K) (m * K) a b ≤ P) (a b : ℝ) :
    ∑ x ∈ s with (∃ k : ℤ, (q x).1 + k ∈ Set.Icc a (a + 1 / n)) ∧
        ∃ k : ℤ, (q x).2 + k ∈ Set.Icc b (b + 1 / m), w x ≤ ((K : ℝ) + 3) ^ 2 * P := by
  have e : ∀ p : ℕ, 0 < p → (1 : ℝ) / p = K / ((p * K : ℕ) : ℝ) := fun p hp => by
    push_cast; field_simp
  set T := fun x => (∑ i ∈ range (K + 3),
      tentPer (n * K) ((q x).1 - (a + ((i : ℝ) - 1) / (n * K : ℕ)))) *
    ∑ j ∈ range (K + 3), tentPer (m * K) ((q x).2 - (b + ((j : ℝ) - 1) / (m * K : ℕ)))
  have hT : ∀ x, 0 ≤ T x := fun x =>
    mul_nonneg (sum_nonneg fun _ _ => tentPer_nonneg _ _) (sum_nonneg fun _ _ => tentPer_nonneg _ _)
  calc _ ≤ ∑ x ∈ s, w x * T x := by
        rw [sum_filter]
        refine sum_le_sum fun x hx => ?_
        split_ifs with hbox
        · refine le_mul_of_one_le_right (hw x hx) (one_le_mul_of_one_le_of_one_le ?_ ?_)
          · simpa only [sub_sub] using one_le_sum_tentPer (Q := n * K) (K := K) (by positivity)
              (e n hn ▸ hbox.1)
          · simpa only [sub_sub] using one_le_sum_tentPer (Q := m * K) (K := K) (by positivity)
              (e m hm ▸ hbox.2)
        · exact mul_nonneg (hw x hx) (hT x)
    _ = ∑ i ∈ range (K + 3), ∑ j ∈ range (K + 3), tentSum s w q (n * K) (m * K)
          (a + ((i : ℝ) - 1) / (n * K : ℕ)) (b + ((j : ℝ) - 1) / (m * K : ℕ)) :=
      (sum_sum_tentSum s w q _ _ _ _ _ _).symm
    _ ≤ ∑ _i ∈ range (K + 3), ∑ _j ∈ range (K + 3), P :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _
    _ = _ := by simp; ring

open Classical in
/-- An open box carries at least the translates inside it. -/
theorem le_box_of_tents (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 0 < n) (hm : 0 < m) (hK : 2 ≤ K)
    (h : ∀ a b, P ≤ tentSum s w q (n * K) (m * K) a b) (a b : ℝ) :
    ((K : ℝ) - 1) ^ 2 * P ≤
      ∑ x ∈ s with (∃ k : ℤ, (q x).1 + k ∈ Set.Ioo a (a + 1 / n)) ∧
        ∃ k : ℤ, (q x).2 + k ∈ Set.Ioo b (b + 1 / m), w x := by
  have e : ∀ p : ℕ, 0 < p → (1 : ℝ) / p = K / ((p * K : ℕ) : ℝ) := fun p hp => by
    push_cast; field_simp
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  set U := fun x => ∑ i ∈ Ico 1 K, tentPer (n * K) ((q x).1 - (a + (i : ℝ) / (n * K : ℕ)))
  set V := fun x => ∑ j ∈ Ico 1 K, tentPer (m * K) ((q x).2 - (b + (j : ℝ) / (m * K : ℕ)))
  have hU := fun x => sum_tentPer_Ico_le (Q := n * K) (le_trans hK (Nat.le_mul_of_pos_left K hn))
    (Nat.le_mul_of_pos_left K hn) (q x).1 a
  have hV := fun x => sum_tentPer_Ico_le (Q := m * K) (le_trans hK (Nat.le_mul_of_pos_left K hm))
    (Nat.le_mul_of_pos_left K hm) (q x).2 b
  simp only [sub_sub] at hU hV
  calc ((K : ℝ) - 1) ^ 2 * P = ∑ _i ∈ Ico 1 K, ∑ _j ∈ Ico 1 K, P := by
        simp [Nat.cast_sub (by omega : 1 ≤ K)]; ring
    _ ≤ ∑ i ∈ Ico 1 K, ∑ j ∈ Ico 1 K, tentSum s w q (n * K) (m * K)
          (a + (i : ℝ) / (n * K : ℕ)) (b + (j : ℝ) / (m * K : ℕ)) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _
    _ = ∑ x ∈ s, w x * (U x * V x) := sum_sum_tentSum s w q _ _ _ _ _ _
    _ ≤ _ := by
      rw [sum_filter]
      refine sum_le_sum fun x hx => ?_
      split_ifs with hbox
      · exact mul_le_of_le_one_right (hw x hx) (mul_le_one₀ (hU x).1
          (sum_nonneg fun _ _ => tentPer_nonneg _ _) (hV x).1)
      · rw [not_and_or] at hbox
        rcases hbox with hb | hb
        · have : U x = 0 := by_contra fun hne => hb (by rw [e n hn]; exact (hU x).2 hne)
          simp [this]
        · have : V x = 0 := by_contra fun hne => hb (by rw [e m hm]; exact (hV x).2 hne)
          simp [this]

end Hyperbolic.GoodPants

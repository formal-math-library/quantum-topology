import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A closed plane curve that snakes through a slab

The curve goes down at `x = 1`, up at `x = 2`, and so on up to `x = 2k + 1`, turns round below all
the other turns and comes back up at `x = -1`. It is parametrised so that the pass at `x = j + 1`
takes the times between `j` and `j + 1`, and one period lasts from `-3/10` to `2k + 2 - 3/10`.
Read along the times of a period it is injective and immersed.

## Main results

* `Canon.SnakeCurve.eq_of_eq`: the curve meets itself nowhere within a period.
* `Canon.SnakeCurve.deriv_x_ne_zero_or`: it is immersed.
* `Canon.SnakeCurve.mem_pass_of_z_mem`: it is in the slab only in the middle of a pass.
-/

noncomputable section

open Set Filter Real Topology
open scoped ContDiff

namespace Canon.SnakeCurve

variable {k : ℕ} {T : ℝ}

/-- The turn from one pass to the next, around an integer time. -/
def turn (u : ℝ) : ℝ := smoothTransition (2 * u + 1 / 2)

/-- The long turn back from the last pass. -/
def back (u : ℝ) : ℝ := smoothTransition (4 * u + 1 / 2)

/-- The horizontal coordinate. -/
def x (k : ℕ) (T : ℝ) : ℝ :=
  -1 + 2 * turn T + ∑ j ∈ Finset.range (2 * k), turn (T - (j + 1)) -
    (2 * k + 2) * back (T - (2 * k + 1))

/-- The deepening of the long turn. -/
def deep (k : ℕ) (T : ℝ) : ℝ :=
  smoothTransition (8 * (T - (2 * k + 1)) + 2) * smoothTransition (2 - 8 * (T - (2 * k + 1)))

/-- The height. -/
def z (k : ℕ) (T : ℝ) : ℝ := 1 / 2 + 2 * cos (π * T) * (1 + 2 * deep k T)

theorem turn_of_le {u : ℝ} (h : u ≤ -1 / 4) : turn u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem turn_of_ge {u : ℝ} (h : 1 / 4 ≤ u) : turn u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem monotone_turn : Monotone turn := fun _ _ h =>
  smoothTransition.monotone (by linarith)

theorem turn_lt_turn {u v : ℝ} (huv : u < v) (hu : u < 1 / 4) (hv : -1 / 4 < v) :
    turn u < turn v := by
  refine (smoothTransition.monotone (le_max_left _ (0 : ℝ))).trans_lt
    ((smoothTransition_strictMonoOn ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
      ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩ ?_).trans_le
      (smoothTransition.monotone (min_le_left _ (1 : ℝ))))
  rw [max_lt_iff]
  constructor <;> rw [lt_min_iff] <;> constructor <;> linarith

theorem back_of_le {u : ℝ} (h : u ≤ -1 / 8) : back u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem back_of_ge {u : ℝ} (h : 1 / 8 ≤ u) : back u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem back_lt_back {u v : ℝ} (huv : u < v) (hu : -1 / 8 ≤ u) (hv : v ≤ 1 / 8) :
    back u < back v :=
  smoothTransition_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)

theorem contDiff_x : ContDiff ℝ ∞ (x k) := by
  have h : ∀ a b c : ℝ, ContDiff ℝ ∞ fun T : ℝ => smoothTransition (a * (T - b) + c) :=
    fun a b c => smoothTransition.contDiff.comp (by fun_prop)
  have ht : ∀ b : ℝ, ContDiff ℝ ∞ fun T : ℝ => turn (T - b) := fun b => h 2 b _
  have h0 : ContDiff ℝ ∞ turn := smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.add (contDiff_const.mul h0)).add
    (ContDiff.sum fun j _ => ht _)).sub (contDiff_const.mul (h 4 _ _))

theorem contDiff_deep : ContDiff ℝ ∞ (deep k) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_z : ContDiff ℝ ∞ (z k) :=
  contDiff_const.add ((contDiff_const.mul (contDiff_cos.comp (by fun_prop))).mul
    (contDiff_const.add (contDiff_const.mul contDiff_deep)))

theorem deep_eq_zero (h : T ≤ 2 * k + 3 / 4 ∨ (2 * k + 5 / 4 : ℝ) ≤ T) : deep k T = 0 := by
  rcases h with h | h
  · rw [deep, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [deep, smoothTransition.zero_of_nonpos (x := 2 - 8 * (T - (2 * k + 1))) (by linarith),
      mul_zero]

theorem deep_eq_one (h : |T - (2 * k + 1)| ≤ 1 / 8) : deep k T = 1 := by
  rw [abs_le] at h
  rw [deep, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

theorem deep_nonneg (k : ℕ) (T : ℝ) : 0 ≤ deep k T :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem monotoneOn_deep : MonotoneOn (deep k) (Iic (2 * k + 1)) := fun a ha b hb hab => by
  simp only [mem_Iic] at ha hb
  rcases le_or_gt (2 * k + 1 - 1 / 8 : ℝ) b with h | h
  · rw [deep_eq_one (T := b) (by rw [abs_le]; constructor <;> linarith)]
    exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)
  · simp only [deep]
    rw [smoothTransition.one_of_one_le (x := 2 - 8 * (a - (2 * k + 1))) (by linarith),
      smoothTransition.one_of_one_le (x := 2 - 8 * (b - (2 * k + 1))) (by linarith), mul_one,
      mul_one]
    exact smoothTransition.monotone (by linarith)

theorem antitoneOn_deep : AntitoneOn (deep k) (Ici (2 * k + 1)) := fun a ha b hb hab => by
  simp only [mem_Ici] at ha hb
  rcases le_or_gt a (2 * k + 1 + 1 / 8 : ℝ) with h | h
  · rw [deep_eq_one (T := a) (by rw [abs_le]; constructor <;> linarith)]
    exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)
  · simp only [deep]
    rw [smoothTransition.one_of_one_le (x := 8 * (a - (2 * k + 1)) + 2) (by linarith),
      smoothTransition.one_of_one_le (x := 8 * (b - (2 * k + 1)) + 2) (by linarith), one_mul,
      one_mul]
    exact smoothTransition.monotone (by linarith)

/-! ### Values -/

/-- The sum of the turns passed by a time between two of them. -/
theorem sum_turn (n j : ℕ) (hj : j ≤ n) (h₁ : j + 1 / 4 ≤ T) (h₂ : j = n ∨ T ≤ j + 3 / 4) :
    ∑ i ∈ Finset.range n, turn (T - (i + 1)) = j := by
  rw [← Finset.sum_range_add_sum_Ico _ hj, Finset.sum_eq_zero (s := Finset.Ico j n), add_zero,
    Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hi
    exact turn_of_ge (by linarith)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have : (j : ℝ) ≤ i := by exact_mod_cast hi.1
    rcases h₂ with rfl | h₂
    · omega
    · exact turn_of_le (by linarith)

/-- On a pass the curve is vertical. -/
theorem x_pass {j : ℕ} (hj : j ≤ 2 * k) (h₁ : j + 1 / 4 ≤ T)
    (h₂ : T ≤ j + 3 / 4 ∨ (j = 2 * k ∧ T ≤ 2 * k + 7 / 8)) : x k T = j + 1 := by
  have hsum : ∑ i ∈ Finset.range (2 * k), turn (T - (i + 1)) = j :=
    sum_turn _ _ hj h₁ (h₂.elim Or.inr fun h => Or.inl h.1)
  have hle : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
  have hb : back (T - (2 * k + 1)) = 0 := back_of_le (by
    rcases h₂ with h₂ | h₂ <;> linarith [h₂])
  rw [x, hsum, hb, turn_of_ge (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
  ring

theorem x_left (h : T ≤ -1 / 4) : x k T = -1 := by
  rw [x, turn_of_le h, back_of_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
    Finset.sum_eq_zero fun i _ => turn_of_le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
  ring

theorem x_right (h : 2 * k + 9 / 8 ≤ T) : x k T = -1 := by
  rw [x, sum_turn (2 * k) (2 * k) le_rfl (by push_cast; linarith) (Or.inl rfl),
    turn_of_ge (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), back_of_ge (by linarith)]
  push_cast
  ring

theorem x_lt_x_turn {a b : ℝ} {j : ℕ} (hj : j ≤ 2 * k) (hab : a < b) (hb : b ≤ 2 * k + 7 / 8)
    (h₁ : a < j + 1 / 4) (h₂ : j - 1 / 4 < b) : x k a < x k b := by
  simp only [x, back_of_le (show a - (2 * (k : ℝ) + 1) ≤ -1 / 8 by linarith),
    back_of_le (show b - (2 * (k : ℝ) + 1) ≤ -1 / 8 by linarith)]
  have hle : turn a ≤ turn b := monotone_turn hab.le
  have hsle : ∀ i : ℕ, turn (a - (i + 1)) ≤ turn (b - (i + 1)) := fun i =>
    monotone_turn (by linarith)
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · push_cast at h₁ h₂
    linarith [turn_lt_turn hab (by linarith) (by linarith),
      Finset.sum_le_sum (s := Finset.range (2 * k)) fun i _ => hsle i]
  · have : ∑ i ∈ Finset.range (2 * k), turn (a - (i + 1)) <
        ∑ i ∈ Finset.range (2 * k), turn (b - (i + 1)) := by
      refine Finset.sum_lt_sum (fun i _ => hsle i) ⟨j - 1, Finset.mem_range.2 (by omega), ?_⟩
      have : ((j - 1 : ℕ) : ℝ) + 1 = j := by rw [Nat.cast_sub hpos]; simp
      rw [this]
      exact turn_lt_turn (by linarith) (by linarith) (by linarith)
    linarith

theorem x_back {a b : ℝ} (hab : a < b) (ha : 2 * k + 7 / 8 ≤ a) (hb : b ≤ 2 * k + 9 / 8) :
    x k b < x k a := by
  have hs : ∀ T : ℝ, 2 * k + 7 / 8 ≤ T →
      ∑ i ∈ Finset.range (2 * k), turn (T - (i + 1)) = (2 * k : ℕ) := fun T hT =>
    sum_turn _ _ le_rfl (by push_cast; linarith) (Or.inl rfl)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [x, hs a ha, hs b (by linarith), turn_of_ge (show (1 : ℝ) / 4 ≤ a by linarith),
    turn_of_ge (show (1 : ℝ) / 4 ≤ b by linarith)]
  have := back_lt_back (u := a - (2 * k + 1)) (v := b - (2 * k + 1)) (by linarith) (by linarith)
    (by linarith)
  nlinarith

theorem cos_nat_add (j : ℕ) (u : ℝ) : cos (π * (j + u)) = (-1 : ℝ) ^ j * cos (π * u) := by
  rw [mul_add, mul_comm π (j : ℝ), add_comm, cos_add_nat_mul_pi]

theorem sin_nat_add (j : ℕ) (u : ℝ) : sin (π * (j + u)) = (-1 : ℝ) ^ j * sin (π * u) := by
  rw [mul_add, mul_comm π (j : ℝ), add_comm, sin_add_nat_mul_pi]

theorem one_lt_two_mul_cos {u : ℝ} (h : |u| ≤ 1 / 4) : 1 < 2 * cos (π * u) := by
  rw [← cos_abs, abs_mul, abs_of_pos pi_pos]
  have h' : cos (π / 4) ≤ cos (π * |u|) := cos_le_cos_of_nonneg_of_le_pi
    (by positivity) (by linarith [pi_pos]) (by nlinarith [pi_pos])
  rw [cos_pi_div_four] at h'
  nlinarith [one_lt_sqrt_two]

/-- Near an integer time the height is outside the slab. -/
theorem z_notMem {j : ℕ} (h : |T - j| ≤ 1 / 4) : z k T ∉ Icc (0 : ℝ) 1 := by
  rintro ⟨h₁, h₂⟩
  have hd := deep_nonneg k T
  have hc := one_lt_two_mul_cos h
  rw [z, show T = (j : ℝ) + (T - j) by ring, cos_nat_add, ← show T = (j : ℝ) + (T - j) by ring]
    at h₁ h₂
  rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [e] at h₁ h₂ <;> nlinarith

/-- The height in the middle of a pass. -/
theorem z_pass {j : ℕ} {u : ℝ} (hu : |u| ≤ 1 / 4) :
    z k (j + 1 / 2 + u) = 1 / 2 - 2 * (-1) ^ j * sin (π * u) := by
  rw [abs_le] at hu
  have hd : deep k (j + 1 / 2 + u) = 0 := deep_eq_zero (by
    rcases le_or_gt j (2 * k) with h | h
    · have : (j : ℝ) ≤ 2 * k := by exact_mod_cast h
      exact Or.inl (by linarith)
    · have : (2 * k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact Or.inr (by linarith))
  rw [z, hd, add_assoc, cos_nat_add, show π * (1 / 2 + u) = π * u + π / 2 by ring,
    cos_add_pi_div_two]
  ring

/-- Within a period the curve is in the slab only in the middle of a pass. -/
theorem mem_pass_of_z_mem (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10)
    (h : z k T ∈ Icc (0 : ℝ) 1) : ∃ j ≤ 2 * k + 1, |T - (j + 1 / 2)| < 1 / 4 := by
  rcases lt_or_ge T 0 with hneg | hpos
  · refine absurd h (show z k T ∉ _ from ?_)
    have : z k T = 1 / 2 + 2 * cos (π * T) := by
      rw [z, deep_eq_zero (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))]; ring
    rw [this]
    intro hz
    have hc : cos (π / 3) ≤ cos (π * T) := by
      rw [← cos_abs (π * T), abs_mul, abs_of_pos pi_pos, abs_of_neg hneg]
      exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by linarith [pi_pos])
        (by nlinarith [pi_pos])
    rw [cos_pi_div_three] at hc
    linarith [hz.2]
  refine ⟨⌊T⌋₊, Nat.lt_succ_iff.1 ((Nat.floor_lt hpos).2 (by push_cast; linarith)), ?_⟩
  have hl := Nat.floor_le hpos
  have hu := Nat.lt_floor_add_one T
  by_contra hne
  rcases le_or_gt T (⌊T⌋₊ + 1 / 2) with hh | hh
  · rw [not_lt, abs_of_nonpos (by linarith)] at hne
    exact z_notMem (j := ⌊T⌋₊) (by rw [abs_le]; constructor <;> linarith) h
  · rw [not_lt, abs_of_pos (by linarith)] at hne
    exact z_notMem (j := ⌊T⌋₊ + 1) (by push_cast; rw [abs_le]; constructor <;> linarith) h

/-! ### Monotone pieces of the height -/

theorem z_lt_z_pass {a b : ℝ} {j : ℕ} (hj : j ≤ 2 * k) (ha : j + 1 / 4 ≤ a) (hab : a < b)
    (hb : b ≤ j + 3 / 4 ∨ (j = 2 * k ∧ b ≤ 2 * k + 1)) :
    (-1) ^ j * z k b < (-1) ^ j * z k a := by
  have hj' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
  have hb1 : b ≤ j + 1 := by
    rcases hb with h | ⟨rfl, h⟩
    · linarith
    · push_cast; linarith
  have hz : ∀ c : ℝ, (-1) ^ j * z k c =
      (-1) ^ j / 2 + 2 * cos (π * (c - j)) * (1 + 2 * deep k c) := fun c => by
    rw [z, show π * c = π * ((j : ℝ) + (c - j)) by ring, cos_nat_add]
    rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [e] <;> ring
  rw [hz, hz]
  have hcos : cos (π * (b - j)) < cos (π * (a - j)) :=
    cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  rcases hb with hb | ⟨rfl, hb⟩
  · rw [deep_eq_zero (Or.inl (show a ≤ 2 * k + 3 / 4 by linarith)),
      deep_eq_zero (Or.inl (show b ≤ 2 * k + 3 / 4 by linarith))]
    linarith
  · push_cast at *
    have hmono : deep k a ≤ deep k b :=
      monotoneOn_deep (show a ∈ Iic _ by simp; linarith) (show b ∈ Iic _ by simp; linarith) hab.le
    rcases le_or_gt b (2 * k + 3 / 4) with hb' | hb'
    · rw [deep_eq_zero (Or.inl (show a ≤ 2 * k + 3 / 4 by linarith)), deep_eq_zero (Or.inl hb')]
      linarith
    · have hneg : cos (π * (b - 2 * k)) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      rcases le_or_gt (cos (π * (a - 2 * k))) 0 with hc | hc
      · nlinarith [deep_nonneg k a]
      · have : deep k a = 0 := deep_eq_zero (Or.inl (by
          by_contra hh
          rw [not_le] at hh
          exact absurd hc (not_lt.2 (cos_nonpos_of_pi_div_two_le_of_le
            (by nlinarith [pi_pos]) (by nlinarith [pi_pos])))))
        rw [this]
        nlinarith [deep_nonneg k b]

theorem z_lt_z_return {a b : ℝ} (ha : 2 * k + 1 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * k + 2) : z k a < z k b := by
  have hcc : ∀ c : ℝ, cos (π * c) = -cos (π * (c - (2 * k + 1))) := fun c => by
    rw [show π * c = π * (((2 * k + 1 : ℕ) : ℝ) + (c - (2 * k + 1))) by push_cast; ring,
      cos_nat_add, pow_succ, pow_mul]
    simp
  rw [z, z, hcc a, hcc b]
  have hcos : cos (π * (b - (2 * k + 1))) < cos (π * (a - (2 * k + 1))) :=
    cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  have hanti : deep k b ≤ deep k a := antitoneOn_deep ha (ha.trans hab.le) hab.le
  rcases le_or_gt (2 * k + 5 / 4 : ℝ) a with h | h
  · rw [deep_eq_zero (Or.inr h), deep_eq_zero (Or.inr (h.trans hab.le))]
    linarith
  · have hca : 0 < cos (π * (a - (2 * k + 1))) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    nlinarith [deep_nonneg k b]

theorem z_back {a : ℝ} (h : |a - (2 * k + 1)| < 1 / 8) : z k a < z k (2 * k + 7 / 8) := by
  simp only [z]
  rw [deep_eq_one h.le, deep_eq_one (by rw [abs_le]; constructor <;> linarith)]
  have hcc : ∀ u : ℝ, cos (π * (2 * k + 1 + u)) = -cos (π * u) := fun u => by
    rw [show π * (2 * (k : ℝ) + 1 + u) = π * (((2 * k + 1 : ℕ) : ℝ) + u) by push_cast; ring,
      cos_nat_add, pow_succ, pow_mul]
    simp
  rw [show a = 2 * (k : ℝ) + 1 + (a - (2 * k + 1)) by ring, hcc,
    show (2 * (k : ℝ) + 7 / 8) = 2 * k + 1 + -(1 / 8) by ring, hcc]
  have : cos (π * (1 / 8)) < cos (π * |a - (2 * k + 1)|) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by nlinarith [pi_pos])
  rw [← cos_abs (π * -(1 / 8)), ← cos_abs (π * (a - (2 * k + 1))), abs_mul, abs_mul,
    abs_of_pos pi_pos, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith

/-- The height before the long turn is above that turn. -/
theorem le_z (h : T ≤ 2 * k + 7 / 8) : z k (2 * k + 7 / 8) ≤ z k T := by
  have hval : ∀ c : ℝ, (2 * k + 1 / 4 : ℝ) ≤ c → c ≤ 2 * k + 7 / 8 →
      z k (2 * k + 7 / 8) ≤ z k c := fun c hc hc' => by
    rcases hc'.lt_or_eq with hlt | rfl
    · have := z_lt_z_pass (k := k) (j := 2 * k) le_rfl (by push_cast; linarith) hlt
        (Or.inr ⟨rfl, by linarith⟩)
      simpa [pow_mul] using this.le
    · exact le_rfl
  rcases le_or_gt (2 * k + 3 / 4 : ℝ) T with h' | h'
  · exact hval T (by linarith) h
  · have hlow : z k (2 * k + 7 / 8) < -3 / 2 := by
      rw [z, deep_eq_one (by rw [abs_le]; constructor <;> linarith),
        show π * (2 * (k : ℝ) + 7 / 8) = π * (((2 * k + 1 : ℕ) : ℝ) + -(1 / 8)) by
          push_cast; ring, cos_nat_add, pow_succ, pow_mul]
      have := one_lt_two_mul_cos (u := -(1 / 8)) (by norm_num)
      simp at this ⊢
      linarith
    have hT : z k T = 1 / 2 + 2 * cos (π * T) := by
      rw [z, deep_eq_zero (Or.inl h'.le)]; ring
    linarith [neg_one_le_cos (π * T)]

/-- Within a period the curve meets itself nowhere. -/
theorem eq_of_eq {s t : ℝ} (hs₀ : -3 / 10 ≤ s) (hs₁ : s < 2 * k + 2 - 3 / 10)
    (ht₀ : -3 / 10 ≤ t) (ht₁ : t < 2 * k + 2 - 3 / 10) (hx : x k s = x k t)
    (hz : z k s = z k t) : s = t := by
  by_contra hne
  wlog hst : s < t generalizing s t
  · exact this ht₀ ht₁ hs₀ hs₁ hx.symm hz.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hst) (Ne.symm hne))
  rcases le_or_gt t (2 * k + 7 / 8) with ht | ht
  · -- both before the long turn
    rcases lt_or_ge s (1 / 4) with hs | hs
    · rcases lt_or_ge (-1 / 4) t with ht' | ht'
      · exact (x_lt_x_turn (j := 0) (by omega) hst ht (by push_cast; linarith)
          (by push_cast; linarith)).ne hx
      · have h0 : ∀ c : ℝ, c ≤ 0 → z k c = 1 / 2 + 2 * cos (π * c) := fun c hc => by
          rw [z, deep_eq_zero (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))]; ring
        rw [h0 s (by linarith), h0 t (by linarith)] at hz
        have : cos (π * s) < cos (π * t) := by
          rw [← cos_neg (π * s), ← cos_neg (π * t)]
          exact cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
            (by nlinarith [pi_pos])
        linarith
    · obtain ⟨j, hjdef⟩ : ∃ j, j = ⌊s - 1 / 4⌋₊ := ⟨_, rfl⟩
      have hl := Nat.floor_le (show (0 : ℝ) ≤ s - 1 / 4 by linarith)
      have hu := Nat.lt_floor_add_one (s - 1 / 4)
      rw [← hjdef] at hl hu
      have hj : j ≤ 2 * k := hjdef ▸ Nat.lt_succ_iff.1 ((Nat.floor_lt (by linarith)).2
        (by push_cast; linarith))
      rcases lt_or_ge j (2 * k) with hj' | hj'
      · rcases le_or_gt t (j + 3 / 4) with ht' | ht'
        · exact absurd hz (fun e => (z_lt_z_pass hj (by linarith) hst (Or.inl ht')).ne
            (by rw [e]))
        · exact (x_lt_x_turn (j := j + 1) hj' hst ht (by push_cast; linarith)
            (by push_cast; linarith)).ne hx
      · obtain rfl : j = 2 * k := le_antisymm hj hj'
        push_cast at hl
        exact absurd hz (fun e => (z_lt_z_pass (j := 2 * k) le_rfl (by push_cast; linarith) hst
          (Or.inr ⟨rfl, by linarith⟩)).ne (by rw [e]))
  · rcases lt_or_ge t (2 * k + 9 / 8) with ht' | ht'
    · rcases le_or_gt s (2 * k + 7 / 8) with hs | hs
      · have := z_back (k := k) (a := t) (by rw [abs_lt]; constructor <;> linarith)
        linarith [le_z hs]
      · exact (x_back hst hs.le ht'.le).ne hx.symm
    · rw [x_right ht'] at hx
      rcases le_or_gt s (2 * k + 7 / 8) with hs | hs
      · rcases le_or_gt s (-1 / 4) with hs' | hs'
        · have hper : z k s = z k (s + (2 * k + 2)) := by
            rw [z, z, deep_eq_zero (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])),
              deep_eq_zero (Or.inr (by linarith)),
              show π * (s + (2 * (k : ℝ) + 2)) = π * s + ((k + 1 : ℕ) : ℝ) * (2 * π) by
                push_cast; ring, cos_add_nat_mul_two_pi]
          exact (z_lt_z_return (k := k) (by linarith) (show t < s + (2 * k + 2) by linarith)
            (by linarith)).ne (hz.symm.trans hper)
        · have := x_lt_x_turn (k := k) (j := 0) (a := -3 / 10) (b := s) (by omega)
            (by linarith) hs (by norm_num) (by push_cast; linarith)
          rw [x_left (by norm_num)] at this
          linarith
      · rcases lt_or_ge s (2 * k + 9 / 8) with hs' | hs'
        · have := x_back (k := k) (a := s) (b := 2 * k + 9 / 8) hs' hs.le le_rfl
          rw [x_right le_rfl] at this
          linarith
        · exact (z_lt_z_return (by linarith) hst (by linarith)).ne hz

/-! ### Velocity -/

theorem deriv_z (T : ℝ) : deriv (z k) T = 2 * (-sin (π * T) * π) * (1 + 2 * deep k T) +
    2 * cos (π * T) * (2 * deriv (deep k) T) := by
  have hd : HasDerivAt (deep k) (deriv (deep k) T) T :=
    (contDiff_deep.differentiable (by simp) T).hasDerivAt
  have hc : HasDerivAt (fun T => cos (π * T)) (-sin (π * T) * π) T := by
    simpa using ((hasDerivAt_id T).const_mul π).cos
  exact (((hc.const_mul 2).mul ((hd.const_mul 2).const_add 1)).const_add (1 / 2)).deriv

theorem deriv_deep_eq_zero (h : deep k T = 0) : deriv (deep k) T = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun c => by rw [h]; exact deep_nonneg k c)

/-- Away from the turns the height is changing. -/
theorem deriv_z_ne_zero (j : ℕ) (hj : j ≤ 2 * k + 1)
    (h₁ : if j = 2 * k + 1 then 2 * k + 9 / 8 ≤ T else j + 1 / 4 ≤ T)
    (h₂ : if j = 2 * k then T ≤ 2 * k + 7 / 8 else T ≤ j + 3 / 4) :
    deriv (z k) T ≠ 0 := by
  have hlo : (j : ℝ) + 1 / 8 ≤ T := by
    split_ifs at h₁ with e
    · subst e; push_cast; linarith
    · linarith
  have hhi : T ≤ j + 7 / 8 := by
    split_ifs at h₂ with e
    · subst e; push_cast; linarith
    · linarith
  have hs : 0 < sin (π * (T - j)) := sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos])
    (by nlinarith [pi_pos])
  have hd := deep_nonneg k T
  have hsT : sin (π * T) = (-1) ^ j * sin (π * (T - j)) := by
    rw [← sin_nat_add]; ring_nf
  have hcT : cos (π * T) = (-1) ^ j * cos (π * (T - j)) := by
    rw [← cos_nat_add]; ring_nf
  rw [deriv_z, hsT, hcT]
  rcases eq_or_ne (deep k T) 0 with h0 | h0
  · rw [h0, deriv_deep_eq_zero h0]
    rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [e] <;> nlinarith [pi_pos]
  have hwin : j = 2 * k ∧ 2 * k + 3 / 4 < T ∨ j = 2 * k + 1 ∧ T < 2 * k + 5 / 4 := by
    have hwin' : 2 * k + 3 / 4 < T ∧ T < 2 * k + 5 / 4 := by
      constructor <;> by_contra hh <;> rw [not_lt] at hh
      exacts [h0 (deep_eq_zero (Or.inl hh)), h0 (deep_eq_zero (Or.inr hh))]
    rcases lt_trichotomy j (2 * k) with hh | hh | hh
    · have : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hh
      linarith [hwin'.1]
    · exact Or.inl ⟨hh, hwin'.1⟩
    · exact Or.inr ⟨by omega, hwin'.2⟩
  rcases hwin with ⟨rfl, hT⟩ | ⟨rfl, hT⟩
  · have hsign : 0 ≤ deriv (deep k) T := by
      have : T < 2 * k + 1 := by push_cast at hhi; linarith
      exact ((monotoneOn_deep.mono Iio_subset_Iic_self).derivWithin_nonneg
        (x := T)).trans_eq (derivWithin_of_mem_nhds (Iio_mem_nhds this))
    have hc : cos (π * (T - (2 * k : ℕ))) < 0 := by
      push_cast
      exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos]) (by
        push_cast at hhi; nlinarith [pi_pos])
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    nlinarith [pi_pos, mul_pos hs pi_pos]
  · have hsign : deriv (deep k) T ≤ 0 := by
      have : 2 * k + 1 < T := by push_cast at hlo; linarith
      exact (derivWithin_of_mem_nhds (Ioi_mem_nhds this)).symm.trans_le
        (antitoneOn_deep.mono Ioi_subset_Ici_self).derivWithin_nonpos
    have hc : 0 < cos (π * (T - (2 * k + 1 : ℕ))) := by
      push_cast
      push_cast at hlo
      exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    rw [show ((-1 : ℝ)) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
    nlinarith [pi_pos, mul_pos hs pi_pos]

theorem hasDerivAt_turn (u : ℝ) :
    HasDerivAt turn (2 * deriv smoothTransition (2 * u + 1 / 2)) u := by
  have h := (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (2 * u + 1 / 2)).hasDerivAt).comp u (((hasDerivAt_id u).const_mul 2).add_const (1 / 2))
  exact h.congr_deriv (by ring)

theorem deriv_turn_nonneg (u : ℝ) : 0 ≤ deriv turn u := monotone_turn.deriv_nonneg

/-- In the turns the horizontal coordinate is changing. -/
theorem deriv_x_ne_zero {j : ℕ} (hj : j ≤ 2 * k) (h : |T - j| < 1 / 4) :
    deriv (x k) T ≠ 0 := by
  rw [abs_lt] at h
  have hle : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj
  have heq : x k =ᶠ[𝓝 T] fun T =>
      -1 + 2 * turn T + ∑ i ∈ Finset.range (2 * k), turn (T - (i + 1)) := by
    filter_upwards [Iio_mem_nhds (show T < 2 * k + 1 / 4 by linarith)] with c hc
    rw [x, back_of_le (by linarith [mem_Iio.1 hc])]
    ring
  have hd : HasDerivAt (fun T => -1 + 2 * turn T + ∑ i ∈ Finset.range (2 * k), turn (T - (i + 1)))
      (2 * deriv turn T + ∑ i ∈ Finset.range (2 * k), deriv turn (T - (i + 1))) T :=
    (((hasDerivAt_turn T).differentiableAt.hasDerivAt.const_mul 2).const_add (-1)).fun_add
      (HasDerivAt.fun_sum fun i _ => by
        simpa [Function.comp_def] using
          (hasDerivAt_turn (T - (i + 1))).differentiableAt.hasDerivAt.comp T
          ((hasDerivAt_id T).sub_const ((i : ℝ) + 1)))
  rw [heq.deriv_eq, hd.deriv]
  have hpos : ∀ u : ℝ, |u| < 1 / 4 → 0 < deriv turn u := fun u hu => by
    rw [abs_lt] at hu
    rw [(hasDerivAt_turn u).deriv]
    exact mul_pos two_pos (deriv_smoothTransition_pos (by linarith) (by linarith))
  have hnn : 0 ≤ ∑ i ∈ Finset.range (2 * k), deriv turn (T - (i + 1)) :=
    Finset.sum_nonneg fun i _ => deriv_turn_nonneg _
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · push_cast at h
    have := hpos T (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · have hmem : j - 1 ∈ Finset.range (2 * k) := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun i : ℕ => deriv turn (T - (i + 1)))
      (fun i _ => deriv_turn_nonneg _) hmem
    have he : ((j - 1 : ℕ) : ℝ) + 1 = j := by rw [Nat.cast_sub hp]; simp
    simp only [he] at this
    have := hpos (T - j) (by rw [abs_lt]; constructor <;> linarith)
    linarith [deriv_turn_nonneg T]

/-- In the long turn the horizontal coordinate is changing. -/
theorem deriv_x_back_ne_zero (h : |T - (2 * k + 1)| < 1 / 8) : deriv (x k) T ≠ 0 := by
  rw [abs_lt] at h
  have heq : x k =ᶠ[𝓝 T] fun T => (2 * k + 1) - (2 * k + 2) * back (T - (2 * k + 1)) := by
    filter_upwards [Ioi_mem_nhds (show 2 * k + 3 / 4 < T by linarith)] with c hc
    rw [x, sum_turn (2 * k) (2 * k) le_rfl (by push_cast; linarith [mem_Ioi.1 hc]) (Or.inl rfl),
      turn_of_ge (by linarith [mem_Ioi.1 hc, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
    push_cast
    ring
  have hb := (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 * (T - (2 * k + 1)) + 1 / 2)).hasDerivAt).comp T
      ((((hasDerivAt_id T).sub_const (2 * (k : ℝ) + 1)).const_mul 4).add_const (1 / 2))
  have hd : HasDerivAt (fun T => (2 * k + 1 : ℝ) - (2 * k + 2) * back (T - (2 * k + 1))) _ T :=
    (hb.const_mul (2 * (k : ℝ) + 2)).const_sub _
  rw [heq.deriv_eq, hd.deriv]
  have := deriv_smoothTransition_pos (x := 4 * (T - (2 * k + 1)) + 1 / 2) (by linarith)
    (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Within a period the curve is immersed. -/
theorem deriv_x_ne_zero_or (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    deriv (x k) T ≠ 0 ∨ deriv (z k) T ≠ 0 := by
  rcases lt_or_ge T (-1 / 4 : ℝ) with hl | hl
  · refine Or.inr ?_
    rw [deriv_z, deriv_deep_eq_zero (deep_eq_zero
      (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))]
    have hs : sin (π * T) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    nlinarith [mul_pos (neg_pos.2 hs) pi_pos, deep_nonneg k T]
  rcases lt_or_ge T (2 * k + 1 / 4 : ℝ) with h | h
  · rcases lt_or_ge T (1 / 4 : ℝ) with h' | h'
    · rcases eq_or_lt_of_le hl with rfl | hl'
      · refine Or.inr ?_
        rw [deriv_z, deriv_deep_eq_zero (deep_eq_zero
          (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))]
        have hs : sin (π * (-1 / 4)) < 0 :=
          sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        nlinarith [mul_pos (neg_pos.2 hs) pi_pos, deep_nonneg k (-1 / 4)]
      · exact Or.inl (deriv_x_ne_zero (j := 0) (by omega)
          (by push_cast; rw [abs_lt]; constructor <;> linarith))
    · set j := ⌊T - 1 / 4⌋₊ with hjdef
      have hl' := Nat.floor_le (show (0 : ℝ) ≤ T - 1 / 4 by linarith)
      have hu := Nat.lt_floor_add_one (T - 1 / 4)
      rw [← hjdef] at hl' hu
      have hj : j < 2 * k := (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
      rcases le_or_gt T (j + 3 / 4) with ht | ht
      · exact Or.inr (deriv_z_ne_zero j (by omega) (by rw [if_neg (by omega)]; linarith)
          (by rw [if_neg (by omega)]; linarith))
      · exact Or.inl (deriv_x_ne_zero (j := j + 1) hj
          (by push_cast; rw [abs_lt]; constructor <;> linarith))
  · rcases le_or_gt T (2 * k + 7 / 8 : ℝ) with h' | h'
    · exact Or.inr (deriv_z_ne_zero (2 * k) (by omega)
        (by rw [if_neg (by omega)]; push_cast; linarith) (by rw [if_pos rfl]; linarith))
    rcases lt_or_ge T (2 * k + 9 / 8 : ℝ) with h'' | h''
    · exact Or.inl (deriv_x_back_ne_zero (by rw [abs_lt]; constructor <;> linarith))
    · exact Or.inr (deriv_z_ne_zero (2 * k + 1) le_rfl (by rw [if_pos rfl]; linarith)
        (by rw [if_neg (by omega)]; push_cast; linarith))

end Canon.SnakeCurve

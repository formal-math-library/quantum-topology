/-
The bound on the total turning of a closed chain of crossing chords.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Sign.Basic

/-!
# The turning of a closed chain of chords

A chord of the line is a pair `x < y`.  For two crossing chords `x < x' < y < y'` the turning from
the first to the second is `2/π arctan √((x'-x)(y'-y)/((y-x')(y'-x)))`, a number in `(0, 1)`; it
is the negative of this in the other order and zero from a chord to itself.  Along pairwise
crossing chords in increasing order the turning is superadditive.  So a closed chain in which the
`j`th turning has absolute value in `[1/αⱼ, 1 - 1/αⱼ]` or vanishes has total turning at most
`max (∑ (1 - 1/αⱼ) - 2) 0`, and when this is positive and attained each turning is extreme.

## Main results

* `Montesinos.Turning.turn_add_turn_le`: superadditivity.
* `Montesinos.Turning.sum_turn_bound`: the bound and the case of equality.
-/

noncomputable section

open Real

namespace Montesinos.Turning

/-- The cross ratio of two crossing chords `x < x' < y < y'`. -/
def ratio (x y x' y' : ℝ) : ℝ :=
  (x' - x) * (y' - y) / ((y - x') * (y' - x))

/-- The size of the turning of two crossing chords `x < x' < y < y'`. -/
def angle (x y x' y' : ℝ) : ℝ :=
  2 / π * arctan √(ratio x y x' y')

/-- The turning from the chord `x < y` to the chord `x' < y'`. -/
def turn (c c' : ℝ × ℝ) : ℝ :=
  if c.1 < c'.1 then angle c.1 c.2 c'.1 c'.2
  else if c'.1 < c.1 then -angle c'.1 c'.2 c.1 c.2 else 0

/-- Two chords with the first endpoints in increasing order cross. -/
def Crosses (c c' : ℝ × ℝ) : Prop :=
  c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2

/-- The angle of crossing chords lies strictly between zero and one. -/
theorem angle_pos_lt_one {x y x' y' : ℝ} (h₁ : x < x') (h₂ : x' < y) (h₃ : y < y') :
    0 < angle x y x' y' ∧ angle x y x' y' < 1 := by
  have hr : 0 < ratio x y x' y' :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  refine ⟨mul_pos (by positivity) (arctan_pos.2 (sqrt_pos.2 hr)), ?_⟩
  have h := arctan_lt_pi_div_two √(ratio x y x' y')
  rw [angle, div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith

/-- The turning from a chord to itself vanishes. -/
theorem turn_self (c : ℝ × ℝ) : turn c c = 0 := by
  simp [turn]

/-- Increasing crossing chords turn by their angle. -/
theorem turn_of_crosses {c c' : ℝ × ℝ} (h : Crosses c c') :
    turn c c' = angle c.1 c.2 c'.1 c'.2 :=
  if_pos h.1

/-- The turning is antisymmetric. -/
theorem turn_swap (c c' : ℝ × ℝ) : turn c' c = -turn c c' := by
  unfold turn
  rcases lt_trichotomy c.1 c'.1 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- The algebraic inequality behind superadditivity. -/
theorem sq_ineq (P Q R S : ℝ) :
    (S ^ 2 - Q ^ 2) * (P ^ 2 - R ^ 2) * (P * R + Q * S) ^ 2 ≤
      (P ^ 2 + S ^ 2) * (Q ^ 2 + R ^ 2) * (P * S - Q * R) ^ 2 := by
  have h : (P ^ 2 + S ^ 2) * (Q ^ 2 + R ^ 2) * (P * S - Q * R) ^ 2 -
      (S ^ 2 - Q ^ 2) * (P ^ 2 - R ^ 2) * (P * R + Q * S) ^ 2 =
      (P * Q - R * S) ^ 2 * ((P * R + Q * S) ^ 2 + (P * S - Q * R) ^ 2) := by ring
  nlinarith [mul_nonneg (sq_nonneg (P * Q - R * S))
    (add_nonneg (sq_nonneg (P * R + Q * S)) (sq_nonneg (P * S - Q * R)))]

/-- Superadditivity with the first chord moved to `0, ∞` and the others to `-a, b` and `-c, d`. -/
theorem arctan_add_le {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hbd : b < d) (hca : c < a) :
    arctan √(b / a) + arctan √((d - b) * (a - c) / ((a + d) * (b + c))) ≤ arctan √(d / c) := by
  have ha : 0 < a := hc.trans hca
  have hd : 0 < d := hb.trans hbd
  set P := √a with hPd
  set Q := √b with hQd
  set R := √c with hRd
  set S := √d with hSd
  have hP : 0 < P := sqrt_pos.2 ha
  have hQ : 0 < Q := sqrt_pos.2 hb
  have hR : 0 < R := sqrt_pos.2 hc
  have hS : 0 < S := sqrt_pos.2 hd
  have eP : P ^ 2 = a := sq_sqrt ha.le
  have eQ : Q ^ 2 = b := sq_sqrt hb.le
  have eR : R ^ 2 = c := sq_sqrt hc.le
  have eS : S ^ 2 = d := sq_sqrt hd.le
  set t := √((d - b) * (a - c) / ((a + d) * (b + c))) with ht
  have hq : 0 < (d - b) * (a - c) / ((a + d) * (b + c)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have ht0 : 0 < t := sqrt_pos.2 hq
  have hQS : Q < S := sqrt_lt_sqrt hb.le hbd
  have hRP : R < P := sqrt_lt_sqrt hc.le hca
  have hpos : 0 < P * S - Q * R := by nlinarith
  have key : t * (P * R + Q * S) ≤ P * S - Q * R := by
    have h2 : (t * (P * R + Q * S)) ^ 2 ≤ (P * S - Q * R) ^ 2 := by
      rw [mul_pow, sq_sqrt hq.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := sq_ineq P Q R S
      rw [eP, eQ, eR, eS] at this
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hpos.le two_ne_zero).1 h2
  rw [sqrt_div hb.le, sqrt_div hd.le, ← hQd, ← hPd, ← hSd, ← hRd]
  have hlt : Q / P * t < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hP]
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hS.le, mul_pos hQ hR, mul_pos ht0 (mul_pos hP hR)]
  rw [arctan_add hlt]
  refine arctan_strictMono.monotone ?_
  rw [div_le_div_iff₀ (by linarith) hR]
  field_simp
  nlinarith [key]

/-- **Superadditivity**: for pairwise crossing chords in increasing order. -/
theorem turn_add_turn_le {u v w : ℝ × ℝ} (huv : Crosses u v) (hvw : Crosses v w)
    (huw : Crosses u w) : turn u v + turn v w ≤ turn u w := by
  obtain ⟨x₁, y₁⟩ := u
  obtain ⟨x₂, y₂⟩ := v
  obtain ⟨x₃, y₃⟩ := w
  rw [turn_of_crosses huv, turn_of_crosses hvw, turn_of_crosses huw, angle, angle, angle,
    ← mul_add]
  simp only [Crosses] at huv hvw huw
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set b := (x₂ - x₁) / (y₁ - x₂) with hb
  set a := (y₂ - x₁) / (y₂ - y₁) with ha
  set d := (x₃ - x₁) / (y₁ - x₃) with hd
  set c := (y₃ - x₁) / (y₃ - y₁) with hc
  have n₁ : y₁ - x₂ ≠ 0 := by linarith
  have n₂ : y₂ - y₁ ≠ 0 := by linarith
  have n₃ : y₁ - x₃ ≠ 0 := by linarith
  have n₄ : y₃ - y₁ ≠ 0 := by linarith
  have n₅ : y₂ - x₁ ≠ 0 := by linarith
  have n₆ : y₃ - x₁ ≠ 0 := by linarith
  have n₇ : y₂ - x₃ ≠ 0 := by linarith
  have n₈ : y₃ - x₂ ≠ 0 := by linarith
  have n₀ : y₁ - x₁ ≠ 0 := by linarith
  have e₁ : ratio x₁ y₁ x₂ y₂ = b / a := by
    rw [ratio, hb, ha]; field_simp
  have e₂ : ratio x₁ y₁ x₃ y₃ = d / c := by
    rw [ratio, hd, hc]; field_simp
  have d₁ : d - b = (x₃ - x₂) * (y₁ - x₁) / ((y₁ - x₃) * (y₁ - x₂)) := by
    rw [hd, hb]; field_simp; ring
  have d₂ : a - c = (y₁ - x₁) * (y₃ - y₂) / ((y₂ - y₁) * (y₃ - y₁)) := by
    rw [ha, hc]; field_simp; ring
  have d₃ : a + d = (y₁ - x₁) * (y₂ - x₃) / ((y₂ - y₁) * (y₁ - x₃)) := by
    rw [ha, hd]; field_simp; ring
  have d₄ : b + c = (y₁ - x₁) * (y₃ - x₂) / ((y₁ - x₂) * (y₃ - y₁)) := by
    rw [hb, hc]; field_simp; ring
  have e₃ : ratio x₂ y₂ x₃ y₃ = (d - b) * (a - c) / ((a + d) * (b + c)) := by
    rw [ratio, d₁, d₂, d₃, d₄]; field_simp
  rw [e₁, e₂, e₃]
  refine arctan_add_le (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
    ?_ ?_
  · have : 0 < d - b := by
      rw [d₁]; exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    linarith
  · have : 0 < a - c := by
      rw [d₂]; exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    linarith

/-- A step of a chain: a chord repeated, or a crossing whose angle is extreme at most as `α`
allows. -/
def IsStep (α : ℕ) (c c' : ℝ × ℝ) : Prop :=
  c = c' ∨ (Crosses c c' ∨ Crosses c' c) ∧
    1 / (α : ℝ) ≤ |turn c c'| ∧ |turn c c'| ≤ 1 - 1 / α

/-- The sign of a turning. -/
theorem turn_neg_iff {α : ℕ} {c c' : ℝ × ℝ} (h : IsStep α c c') :
    turn c c' < 0 ↔ c'.1 < c.1 := by
  rcases h with rfl | ⟨h | h, -, -⟩
  · simp [turn_self]
  · have := (angle_pos_lt_one h.1 h.2.1 h.2.2).1
    rw [turn_of_crosses h]
    simp [h.1.not_gt, this.le.not_gt]
  · rw [turn_swap c' c, turn_of_crosses h]
    exact iff_of_true (by linarith [(angle_pos_lt_one h.1 h.2.1 h.2.2).1]) h.1

/-- Along a nondecreasing chain that ends at a chord crossing the first, the turnings add up to
at most that from the first to the last. -/
theorem sum_turn_le_turn {m : ℕ} {c : ℕ → ℝ × ℝ}
    (hs : ∀ j < m, c j = c (j + 1) ∨ Crosses (c j) (c (j + 1)))
    (hm : (c m).1 < (c 0).2) :
    ∀ k ≤ m, ∑ j ∈ Finset.range k, turn (c j) (c (j + 1)) ≤ turn (c 0) (c k) := by
  have hmono : ∀ i j, i ≤ j → j ≤ m → (c i).1 ≤ (c j).1 ∧ (c i).2 ≤ (c j).2 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => ⟨le_rfl, le_rfl⟩
    | succ j hij ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases hs j (by omega) with e | e
      · rw [← e]; exact ⟨i1, i2⟩
      · exact ⟨i1.trans e.1.le, i2.trans e.2.2.le⟩
  intro k
  induction k with
  | zero => simp [turn_self]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    rcases hs k (by omega) with e | e
    · rw [← e, turn_self, add_zero]; exact ih'
    rcases eq_or_ne (c k) (c 0) with e0 | e0
    · rw [e0, turn_self] at ih'
      rw [e0]
      linarith
    have h0 : Crosses (c 0) (c k) := by
      obtain ⟨a1, a2⟩ := hmono 0 k (by omega) (by omega)
      obtain ⟨b1, -⟩ := hmono k m (by omega) le_rfl
      have hmove : ∀ i ≤ k, c i = c 0 ∨ ((c 0).1 < (c i).1 ∧ (c 0).2 < (c i).2) := by
        intro i hi
        induction i with
        | zero => exact Or.inl rfl
        | succ i ih2 =>
          rcases hs i (by omega) with f | f
          · rw [← f]; exact ih2 (by omega)
          · refine Or.inr ?_
            rcases ih2 (by omega) with g | g
            · rw [← g]; exact ⟨f.1, f.2.2⟩
            · exact ⟨g.1.trans f.1, g.2.trans f.2.2⟩
      obtain ⟨c1, c2⟩ := (hmove k le_rfl).resolve_left e0
      exact ⟨c1, lt_of_le_of_lt b1 hm, c2⟩
    have h1 : Crosses (c 0) (c (k + 1)) :=
      ⟨h0.1.trans e.1, lt_of_le_of_lt (hmono (k + 1) m hk le_rfl).1 hm, h0.2.2.trans e.2.2⟩
    linarith [turn_add_turn_le h0 e h1]

/-- A closed chain with at most one decrease has nonpositive turning. -/
theorem sum_turn_nonpos {n : ℕ} {c : ℕ → ℝ × ℝ} {α : ℕ → ℕ} (hper : ∀ j, c (j + n) = c j)
    (hαper : ∀ j, α (j + n) = α j) (hs : ∀ j, IsStep (α j) (c j) (c (j + 1)))
    (h1 : ∀ i < n, ∀ j < n, turn (c i) (c (i + 1)) < 0 → turn (c j) (c (j + 1)) < 0 → i = j) :
    ∑ j ∈ Finset.range n, turn (c j) (c (j + 1)) ≤ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hex : ∃ i < n, turn (c i) (c (i + 1)) < 0
  · obtain ⟨i, hi, hneg⟩ := hex
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set d : ℕ → ℝ × ℝ := fun k => c (i + 1 + k) with hd
    have hp : Function.Periodic c (m + 1) := hper
    have hrot : ∑ j ∈ Finset.range (m + 1), turn (d j) (d (j + 1)) =
        ∑ j ∈ Finset.range (m + 1), turn (c j) (c (j + 1)) := by
      have hf : Function.Periodic (fun j => turn (c j) (c (j + 1))) (m + 1) := fun j => by
        simp only [show j + (m + 1) + 1 = j + 1 + (m + 1) by omega, hper]
      have hrot' : ∀ k, ∑ j ∈ Finset.range (m + 1), turn (c (k + j)) (c (k + j + 1)) =
          ∑ j ∈ Finset.range (m + 1), turn (c j) (c (j + 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have e1 := Finset.sum_range_succ' (fun j => turn (c (k + j)) (c (k + j + 1))) (m + 1)
          have e2 := Finset.sum_range_succ (fun j => turn (c (k + j)) (c (k + j + 1))) (m + 1)
          have e3 : turn (c (k + (m + 1))) (c (k + (m + 1) + 1)) = turn (c k) (c (k + 1)) := hf k
          rw [e2, e3] at e1
          simp only [add_zero] at e1
          have e4 : ∑ j ∈ Finset.range (m + 1), turn (c (k + 1 + j)) (c (k + 1 + j + 1)) =
              ∑ j ∈ Finset.range (m + 1), turn (c (k + (j + 1))) (c (k + (j + 1) + 1)) :=
            Finset.sum_congr rfl fun j _ => by
              rw [show k + (j + 1) = k + 1 + j by omega]
          linarith
      refine Eq.trans ?_ (hrot' (i + 1))
      simp only [hd, add_assoc]
    have hnn : ∀ j < m, ¬ turn (d j) (d (j + 1)) < 0 := by
      intro j hj h
      have hmod := hp.map_mod_nat (i + 1 + j)
      have hmod' := hp.map_mod_nat (i + 1 + j + 1)
      have hsucc : c ((i + 1 + j) % (m + 1) + 1) = c (i + 1 + j + 1) := by
        rw [← hp.map_mod_nat ((i + 1 + j) % (m + 1) + 1), ← hmod', Nat.mod_add_mod]
      have := h1 i hi ((i + 1 + j) % (m + 1)) (Nat.mod_lt _ (by omega)) hneg
        (by rw [hsucc, hmod]; exact h)
      rcases lt_or_ge (i + 1 + j) (m + 1) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this; omega
    have hlast : d m = c i ∧ d (m + 1) = c (i + 1) := by
      refine ⟨?_, hper (i + 1)⟩
      show c (i + 1 + m) = c i
      rw [show i + 1 + m = i + (m + 1) by omega, hper]
    have hd0 : d 0 = c (i + 1) := rfl
    have hstep : ∀ j < m, d j = d (j + 1) ∨ Crosses (d j) (d (j + 1)) := by
      intro j hj
      rcases hs (i + 1 + j) with e | ⟨e | e, -, -⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ((turn_neg_iff (hs (i + 1 + j))).2 e.1) (hnn j hj)
    have hlt := (turn_neg_iff (hs i)).1 hneg
    have hcross : Crosses (d 0) (d m) := by
      rw [hlast.1, hd0]
      rcases hs i with e | ⟨e | e, -, -⟩
      · rw [← e] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd e.1 hlt.not_gt
      · exact e
    have := sum_turn_le_turn hstep hcross.2.1 m le_rfl
    rw [← hrot, Finset.sum_range_succ, turn_swap (d (m + 1)) (d m), hlast.2, ← hd0]
    linarith
  · push Not at hex
    have hle : ∀ j < n, (c j).1 ≤ (c (j + 1)).1 := fun j hj =>
      not_lt.1 fun h => (hex j hj).not_gt ((turn_neg_iff (hs j)).2 h)
    refine (Finset.sum_eq_zero fun j hj => ?_).le
    rw [Finset.mem_range] at hj
    have htel : ∑ k ∈ Finset.range n, ((c (k + 1)).1 - (c k).1) = 0 := by
      rw [Finset.sum_range_sub (fun k => (c k).1), ← Nat.zero_add n, hper 0, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      sub_nonneg.2 (hle k (Finset.mem_range.1 hk))).1 htel j (Finset.mem_range.2 hj)
    rcases hs j with e | ⟨e | e, -, -⟩
    · rw [e, turn_self]
    · exact absurd e.1 (by linarith)
    · exact absurd e.1 (by linarith)

/-- The excess `∑ (1 - 1/αⱼ) - 2` of the denominators of a chain. -/
def excess (n : ℕ) (α : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 - 1 / (α j : ℝ)) - 2

/-- **The bound**: a closed chain turns by at most the positive part of the excess, and when it
attains a positive excess every turning is extreme. -/
theorem sum_turn_bound {n : ℕ} {c : ℕ → ℝ × ℝ} {α : ℕ → ℕ} (hper : ∀ j, c (j + n) = c j)
    (hαper : ∀ j, α (j + n) = α j) (hα : ∀ j, 1 ≤ α j)
    (hs : ∀ j, IsStep (α j) (c j) (c (j + 1))) :
    ∑ j ∈ Finset.range n, turn (c j) (c (j + 1)) ≤ max (excess n α) 0 ∧
      (0 < excess n α → ∑ j ∈ Finset.range n, turn (c j) (c (j + 1)) = excess n α →
        ∀ j < n, 2 ≤ α j → |turn (c j) (c (j + 1))| = 1 / α j ∨
          |turn (c j) (c (j + 1))| = 1 - 1 / α j) := by
  classical
  by_cases h1 : ∀ i < n, ∀ j < n, turn (c i) (c (i + 1)) < 0 → turn (c j) (c (j + 1)) < 0 → i = j
  · have h := sum_turn_nonpos hper hαper hs h1
    exact ⟨h.trans (le_max_right _ _), fun hA he => by linarith⟩
  push Not at h1
  obtain ⟨i, hi, k, hk, hni, hnk, hik⟩ := h1
  set t : ℕ → ℝ := fun j => turn (c j) (c (j + 1)) with ht
  set m : ℕ → ℝ := fun j => 1 - 1 / (α j : ℝ) - if t j < 0 then 1 else 0 with hm
  have hw : ∀ j, 0 ≤ 1 - 1 / (α j : ℝ) := fun j => by
    rw [sub_nonneg, div_le_one (by have := hα j; positivity)]
    exact_mod_cast hα j
  have hle : ∀ j, t j ≤ m j := by
    intro j
    show turn (c j) (c (j + 1)) ≤ _
    rcases hs j with e | ⟨-, hlo, hhi⟩
    · simp only [hm, ht, ← e, turn_self, lt_irrefl, if_false]
      linarith [hw j]
    · simp only [hm, ht]
      split_ifs with hneg
      · rw [abs_of_neg hneg] at hlo; linarith
      · rw [abs_of_nonneg (not_lt.1 hneg)] at hhi; linarith
  have hsum : ∑ j ∈ Finset.range n, m j ≤ excess n α := by
    rw [hm, excess, Finset.sum_sub_distrib, sub_le_sub_iff_left]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := {i, k}) (by simp [Finset.insert_subset_iff, hi, hk])
      fun j _ _ => by split_ifs <;> norm_num)
    rw [Finset.sum_pair hik, if_pos hni, if_pos hnk]
    norm_num
  refine ⟨((Finset.sum_le_sum fun j _ => hle j).trans hsum).trans (le_max_left _ _),
    fun _ he j hj h2 => ?_⟩
  have heq : ∀ l ∈ Finset.range n, t l = m l :=
    (Finset.sum_eq_sum_iff_of_le fun l _ => hle l).1
      (le_antisymm (Finset.sum_le_sum fun l _ => hle l) (hsum.trans he.ge))
  have e := heq j (Finset.mem_range.2 hj)
  have hα2 : 1 / (α j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast h2)
  simp only [hm, ht] at e
  split_ifs at e with hneg
  · exact Or.inl (by rw [abs_of_neg hneg, e]; ring)
  · exact Or.inr (by rw [abs_of_nonneg (not_lt.1 hneg), e]; ring)

end Montesinos.Turning

end

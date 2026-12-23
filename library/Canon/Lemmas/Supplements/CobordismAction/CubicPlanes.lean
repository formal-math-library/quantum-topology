import Canon.Lemmas.Bordism.Higher.ConstantIntervals
import Canon.Lemmas.Supplements.CobordismAction.FlatPlane
import Canon.Lemmas.Supplements.CobordismAction.ProfileTimes

/-!
# Surfaces over a cubic function

The function `x² + c x³ + b x - 1` with small `c` has a minimum and, unless `c` is zero, a maximum,
and these cancel when `b` grows.  The surface over it is a disc beside a saddle.  It is cut at
intervals in the first direction, which separate the minimum from the maximum, and at intervals in
the second one, which separate their values.

## Main definitions

* `Supplements.CubicPlane.cubic`: the function.
* `Supplements.CubicPlane.Misses`: it takes no values in some intervals of the second direction.
* `Supplements.CubicPlane.IsSelection`: selected cuts at which the times are independent.
* `Supplements.CubicPlane.plane`: the framed bordism with these cuts.

## Main results

* `Supplements.CubicPlane.plane_reindex`, `Supplements.CubicPlane.plane_spatial`: the structure
  maps.
* `Supplements.CubicPlane.isIdle_one`, `Supplements.CubicPlane.isIdle_zero`: cuts that can be
  moved.
-/

open scoped ContDiff
open HigherBord HigherFusion Set

noncomputable section

namespace Supplements.CubicPlane

/-- A cubic function. -/
def cubic (c b x : ℝ) : ℝ :=
  x ^ 2 + c * x ^ 3 + b * x - 1

/-- The left ends of the intervals of the first direction. -/
def crossLeft : Fin 5 → ℝ := ![-3, -2, -1 / 8, 1, 5 / 2]

/-- The right ends of the intervals of the first direction. -/
def crossRight : Fin 5 → ℝ := ![-5 / 2, -1, 1 / 8, 2, 3]

/-- The left ends of the intervals of the second direction. -/
def levelLeft : Fin 3 → ℝ := ![-3, -1 / 2, 9 / 4]

/-- The right ends of the intervals of the second direction. -/
def levelRight : Fin 3 → ℝ := ![-2, 1 / 2, 11 / 4]

/-- The left ends grow. -/
theorem crossLeft_mono : Monotone crossLeft :=
  Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ, crossLeft])

/-- The right ends grow. -/
theorem crossRight_mono : Monotone crossRight :=
  Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ, crossRight])

/-- The left ends grow. -/
theorem levelLeft_mono : Monotone levelLeft :=
  Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ, levelLeft])

/-- The right ends grow. -/
theorem levelRight_mono : Monotone levelRight :=
  Fin.monotone_iff_le_succ.2 (by norm_num [Fin.forall_fin_succ, levelRight])

/-- The intervals of the first direction. -/
theorem crossLeft_lt (i : Fin 5) : crossLeft i < crossRight i := by
  fin_cases i <;> norm_num [crossLeft, crossRight]

/-- The intervals of the second direction. -/
theorem levelLeft_lt (i : Fin 3) : levelLeft i < levelRight i := by
  fin_cases i <;> norm_num [levelLeft, levelRight]

/-- The intervals of the first direction are symmetric. -/
theorem crossLeft_rev (i : Fin 5) : crossLeft i.rev = -crossRight i := by
  fin_cases i <;> norm_num [crossLeft, crossRight, Fin.rev]

/-- The points over the intervals `i` to `i'` of the first direction. -/
def crossing (i i' : Fin 5) : Set ℝ :=
  {x | crossLeft i ≤ x / 2 ∧ x / 2 ≤ crossRight i'}

/-- The critical points of the cubic function. -/
def critical (c b : ℝ) : Set ℝ :=
  {x | 2 * x + c * (3 * x ^ 2) + b = 0}

/-- On the set `S` the cubic function takes no values in the intervals `p` to `q` of the second
direction. -/
def Misses (c b : ℝ) (S : Set ℝ) (p q : Fin 3) : Prop :=
  ∀ x ∈ S, cubic c b x < levelLeft p ∨ levelRight q < cubic c b x

section Misses

variable {c b : ℝ} {S T : Set ℝ} {p p' q q' : Fin 3} {i i' : Fin 5}

/-- On smaller sets the function misses more. -/
theorem Misses.mono (h : Misses c b T p' q') (hS : S ⊆ T) (hp : p' ≤ p) (hq : q ≤ q') :
    Misses c b S p q := fun x hx =>
  (h x (hS hx)).imp (fun h => h.trans_le (levelLeft_mono hp))
    fun h => (levelRight_mono hq).trans_lt h

/-- The reflected function. -/
theorem Misses.neg (h : Misses c b S p q) : Misses (-c) (-b) {x | -x ∈ S} p q := fun x hx => by
  have e : cubic (-c) (-b) x = cubic c b (-x) := by
    simp only [cubic]
    ring
  exact e ▸ h (-x) hx

/-- The reflected points over intervals. -/
theorem neg_mem_crossing {x : ℝ} (h : x ∈ crossing i'.rev i.rev) : -x ∈ crossing i i' := by
  obtain ⟨h₀, h₁⟩ := h
  have h₂ := crossLeft_rev i.rev
  rw [Fin.rev_rev] at h₂
  rw [crossLeft_rev] at h₀
  exact ⟨by linarith, by linarith⟩

/-- The reflected critical points. -/
theorem neg_mem_critical {x : ℝ} (h : x ∈ critical (-c) (-b)) : -x ∈ critical c b := by
  replace h : 2 * x + -c * (3 * x ^ 2) + -b = 0 := h
  change 2 * -x + c * (3 * (-x) ^ 2) + b = 0
  linarith

/-- The reflected function over intervals. -/
theorem Misses.neg_crossing (h : Misses c b (crossing i i') p q) :
    Misses (-c) (-b) (crossing i'.rev i.rev) p q :=
  h.neg.mono (fun _ => neg_mem_crossing) le_rfl le_rfl

/-- The reflected function at its critical points. -/
theorem Misses.neg_critical (h : Misses c b (crossing i i' ∩ critical c b) p q) :
    Misses (-c) (-b) (crossing i'.rev i.rev ∩ critical (-c) (-b)) p q :=
  h.neg.mono (fun _ hx => ⟨neg_mem_crossing hx.1, neg_mem_critical hx.2⟩) le_rfl le_rfl

/-- Far on the left the function is small. -/
theorem misses_crossing_zero (hb : 0 ≤ b) : Misses (2 / 9) b (crossing 0 0) 0 2 := by
  rintro x ⟨h₀, h₁⟩
  replace h₀ : -3 ≤ x / 2 := h₀
  replace h₁ : x / 2 ≤ -5 / 2 := h₁
  left
  change x ^ 2 + 2 / 9 * x ^ 3 + b * x - 1 < -3
  nlinarith [mul_nonneg hb (by linarith : 0 ≤ -x),
    mul_nonneg (by linarith : 0 ≤ -5 - x) (sq_nonneg x)]

/-- On the right the function is large. -/
theorem misses_crossing_three (hb : 0 ≤ b) : Misses (2 / 9) b (crossing 3 3) 0 2 := by
  rintro x ⟨h₀, -⟩
  replace h₀ : 1 ≤ x / 2 := h₀
  right
  change 11 / 4 < x ^ 2 + 2 / 9 * x ^ 3 + b * x - 1
  nlinarith [mul_nonneg hb (by linarith : 0 ≤ x),
    mul_nonneg (by linarith : 0 ≤ x - 2) (sq_nonneg x)]

/-- Near the maximum the function is large. -/
theorem misses_crossing_one (hc : |c| ≤ 2 / 9) : Misses c 0 (crossing 1 1) 0 1 := by
  rintro x ⟨h₀, h₁⟩
  replace h₀ : -2 ≤ x / 2 := h₀
  replace h₁ : x / 2 ≤ -1 := h₁
  right
  change 1 / 2 < x ^ 2 + c * x ^ 3 + 0 * x - 1
  have h : 2 / 9 * x ^ 3 ≤ c * x ^ 3 := by
    have := (abs_le.1 hc).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ -x) (sq_nonneg x)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ x + 4) (by linarith : 0 ≤ -2 - x),
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ x + 4) (by linarith : 0 ≤ -2 - x))
      (by linarith : 0 ≤ -x)]

/-- Near the minimum the function is small. -/
theorem misses_crossing_two (hc : |c| ≤ 2 / 9) : Misses c 0 (crossing 2 2) 1 2 := by
  rintro x ⟨h₀, h₁⟩
  replace h₀ : -1 / 8 ≤ x / 2 := h₀
  replace h₁ : x / 2 ≤ 1 / 8 := h₁
  left
  change x ^ 2 + c * x ^ 3 + 0 * x - 1 < -1 / 2
  have h₂ : |x| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have h₃ : |c * x ^ 3| ≤ 2 / 9 * (1 / 4) ^ 3 := by
    rw [abs_mul, abs_pow]
    gcongr
  have h₄ : x ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h₅ := (le_abs_self (c * x ^ 3)).trans h₃
  norm_num at h₄ h₅ ⊢
  linarith

/-- The critical values without linear term. -/
theorem cubic_of_mem_critical {x : ℝ} (hc : |c| ≤ 2 / 9) (hx : x ∈ critical c 0) :
    x = 0 ∧ cubic c 0 x = -1 ∨ 3 ≤ |x| ∧ 2 ≤ cubic c 0 x := by
  replace hx : 2 * x + c * (3 * x ^ 2) + 0 = 0 := hx
  have h : x * (2 + 3 * (c * x)) = 0 := by linarith
  rcases mul_eq_zero.1 h with rfl | h
  · left
    norm_num [cubic]
  · right
    have h₀ : c * x = -(2 / 3) := by linarith
    have h₁ : 3 ≤ |x| := by
      have h₁ : |c * x| = 2 / 3 := by
        rw [h₀]
        norm_num
      rw [abs_mul] at h₁
      nlinarith [abs_nonneg x]
    refine ⟨h₁, ?_⟩
    rw [cubic, show c * x ^ 3 = c * x * x ^ 2 by ring, h₀, ← sq_abs]
    nlinarith

/-- Without linear term the critical values avoid the first intervals of the second direction. -/
theorem misses_critical (hc : |c| ≤ 2 / 9) (hp : p ≠ 2) : Misses c 0 (critical c 0) p p := by
  intro x hx
  rcases cubic_of_mem_critical hc hx with ⟨-, h⟩ | ⟨-, h⟩ <;> fin_cases p
  · exact .inr (show -2 < _ by linarith)
  · exact .inl (show _ < -1 / 2 by linarith)
  · exact absurd rfl hp
  · exact .inr (show -2 < _ by linarith)
  · exact .inr (show 1 / 2 < _ by linarith)
  · exact absurd rfl hp

/-- The critical values with a linear term. -/
theorem cubic_critical {x : ℝ} (hx : x ∈ critical (2 / 9) b) (hb : 0 ≤ b) :
    cubic (2 / 9) b x ∈ Ioc (-2) 2 := by
  replace hx : 2 * x + 2 / 9 * (3 * x ^ 2) + b = 0 := hx
  have h₁ : -3 ≤ x := by nlinarith
  have h₂ : x ≤ 0 := by nlinarith
  obtain rfl : b = -(2 * x + 2 / 9 * (3 * x ^ 2)) := by linarith
  constructor
  · rw [cubic]
    nlinarith [mul_nonneg (sq_nonneg (2 * x + 3)) (by linarith : 0 ≤ -x)]
  · rw [cubic]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ x + 3),
      mul_nonneg (by linarith : 0 ≤ -x) (by linarith : 0 ≤ x + 3)]

/-- With a linear term the critical values avoid the outer intervals of the second direction. -/
theorem misses_critical_of_ne_one (hb : 0 ≤ b) (hp : p ≠ 1) :
    Misses (2 / 9) b (critical (2 / 9) b) p p := by
  intro x hx
  obtain ⟨h₀, h₁⟩ := cubic_critical hx hb
  fin_cases p
  · exact .inr h₀
  · exact absurd rfl hp
  · exact .inl (show _ < 9 / 4 by linarith)

/-- There is no minimum on the left. -/
theorem misses_critical_left : Misses (2 / 9) 0 (crossing 0 1 ∩ critical (2 / 9) 0) 0 1 := by
  rintro x ⟨⟨-, h₀⟩, hx⟩
  replace h₀ : x / 2 ≤ -1 := h₀
  rcases cubic_of_mem_critical (by norm_num [abs_of_pos]) hx with ⟨rfl, -⟩ | ⟨-, h⟩
  · norm_num at h₀
  · exact .inr (show 1 / 2 < _ by linarith)

/-- There is no maximum on the right. -/
theorem misses_critical_right : Misses (2 / 9) 0 (crossing 2 3 ∩ critical (2 / 9) 0) 1 2 := by
  rintro x ⟨⟨h₀, -⟩, hx⟩
  replace h₀ : -1 / 8 ≤ x / 2 := h₀
  rcases cubic_of_mem_critical (by norm_num [abs_of_pos]) hx with ⟨-, h⟩ | ⟨h, -⟩
  · exact .inl (show _ < -1 / 2 by linarith)
  · replace hx : 2 * x + 2 / 9 * (3 * x ^ 2) + 0 = 0 := hx
    rcases le_abs.1 h with h | h <;> nlinarith

/-- A large linear term cancels the two critical points. -/
theorem misses_critical_two : Misses (2 / 9) 2 (critical (2 / 9) 2) 0 2 := by
  intro x hx
  replace hx : 2 * x + 2 / 9 * (3 * x ^ 2) + 2 = 0 := hx
  nlinarith [sq_nonneg (2 * x + 3)]

/-- Right of the maximum the function is not very small. -/
theorem misses_crossing_bottom : Misses (2 / 9) 0 (crossing 1 3) 0 0 := by
  rintro x ⟨h₀, -⟩
  replace h₀ : -2 ≤ x / 2 := h₀
  right
  change -2 < x ^ 2 + 2 / 9 * x ^ 3 + 0 * x - 1
  nlinarith [mul_nonneg (by linarith : 0 ≤ x + 4) (sq_nonneg x)]

/-- Left of the minimum the function is not very large. -/
theorem misses_crossing_top : Misses (2 / 9) 0 (crossing 0 2) 2 2 := by
  rintro x ⟨-, h₀⟩
  replace h₀ : x / 2 ≤ 1 / 8 := h₀
  left
  change x ^ 2 + 2 / 9 * x ^ 3 + 0 * x - 1 < 9 / 4
  nlinarith [mul_nonneg (sq_nonneg (x + 3)) (by linarith : 0 ≤ 3 / 2 - x)]

end Misses

/-- Selected cuts at which the times over the cubic function are independent: over the cuts of the
first direction it takes no values in the box of the second one, and its critical values are not in
the cuts of the second direction. -/
structure IsSelection {m n : ℕ} (c b : ℝ) (α : Fin (m + 1) →o Fin 5)
    (β : Fin (n + 1) →o Fin 3) : Prop where
  /-- The coefficient is small. -/
  abs_left : |c| ≤ 2 / 9
  /-- The coefficient is bounded. -/
  abs_right : |b| ≤ 2
  /-- The cuts of the first direction. -/
  cross j : Misses c b (crossing (α j) (α j)) (β 0) (β (Fin.last _))
  /-- The cuts of the second direction. -/
  level j : Misses c b (critical c b) (β j) (β j)

namespace IsSelection

variable {m n m' n' : ℕ} {c b : ℝ} {α : Fin (m + 1) →o Fin 5} {β : Fin (n + 1) →o Fin 3}

/-- Some of the selected cuts. -/
theorem comp (h : IsSelection c b α β) (f : Fin (m' + 1) →o Fin (m + 1))
    (g : Fin (n' + 1) →o Fin (n + 1)) : IsSelection c b (α.comp f) (β.comp g) where
  abs_left := h.abs_left
  abs_right := h.abs_right
  cross j := (h.cross (f j)).mono subset_rfl (β.monotone (Fin.zero_le _))
    (β.monotone (Fin.le_last _))
  level j := h.level (g j)

/-- The reflected cuts. -/
theorem neg {α : Fin (m + 1) → Fin 5} {hα : Monotone α}
    (h : IsSelection c b ⟨fun j => (α j.rev).rev, fun _ _ h => Fin.rev_le_rev.2
      (hα (Fin.rev_le_rev.2 h))⟩ β) : IsSelection (-c) (-b) ⟨α, hα⟩ β where
  abs_left := (abs_neg c).trans_le h.abs_left
  abs_right := (abs_neg b).trans_le h.abs_right
  cross j := by
    have h' : Misses (-c) (-b) (crossing (α j.rev.rev).rev.rev (α j.rev.rev).rev.rev) _ _ :=
      (h.cross j.rev).neg_crossing
    rwa [Fin.rev_rev, Fin.rev_rev] at h'
  level j := (h.level j).neg.mono (fun _ => neg_mem_critical) le_rfl le_rfl

/-- Cuts for a minimum and a maximum. -/
theorem pair (hα : ∀ j, α j = 0 ∨ α j = 3 ∨ α j = 1 ∧ β (Fin.last _) ≤ 1 ∨ α j = 2 ∧ 1 ≤ β 0) :
    IsSelection (2 / 9) 0 α β where
  abs_left := by norm_num [abs_of_pos]
  abs_right := by norm_num
  cross j := by
    have hc : |(2 / 9 : ℝ)| ≤ 2 / 9 := by norm_num [abs_of_pos]
    rcases hα j with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact (misses_crossing_zero le_rfl).mono subset_rfl (Fin.zero_le _) (Fin.le_last _)
    · exact (misses_crossing_three le_rfl).mono subset_rfl (Fin.zero_le _) (Fin.le_last _)
    · exact (misses_crossing_one hc).mono subset_rfl (Fin.zero_le _) h'
    · exact (misses_crossing_two hc).mono subset_rfl h' (Fin.le_last _)
  level j := by
    by_cases h : β j = 1
    · exact misses_critical (by norm_num [abs_of_pos]) (h.trans_ne (by decide))
    · exact misses_critical_of_ne_one le_rfl h

/-- The outer cuts. -/
theorem outer (hb : 0 ≤ b) (hb' : b ≤ 2) (hα : ∀ j, α j = 0 ∨ α j = 3) (hβ : ∀ j, β j ≠ 1) :
    IsSelection (2 / 9) b α β where
  abs_left := by norm_num [abs_of_pos]
  abs_right := abs_le.2 ⟨by linarith, hb'⟩
  cross j := by
    rcases hα j with h | h <;> rw [h]
    · exact (misses_crossing_zero hb).mono subset_rfl (Fin.zero_le _) (Fin.le_last _)
    · exact (misses_crossing_three hb).mono subset_rfl (Fin.zero_le _) (Fin.le_last _)
  level j := misses_critical_of_ne_one hb (hβ j)

/-- Cuts for a minimum alone. -/
theorem corner (hc : |c| ≤ 2 / 9)
    (hα : ∀ j, (α j = 1 ∨ α j = 3) ∧ β (Fin.last _) ≤ 1 ∨ α j = 2 ∧ 1 ≤ β 0)
    (hβ : ∀ j, β j ≠ 2) : IsSelection c 0 α β where
  abs_left := hc
  abs_right := by norm_num
  cross j := by
    rcases hα j with ⟨h | h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact (misses_crossing_one hc).mono subset_rfl (Fin.zero_le _) h'
    · have h₀ := (misses_crossing_one (c := -c) ((abs_neg c).trans_le hc)).neg_crossing
      rw [neg_neg, neg_zero] at h₀
      exact h₀.mono subset_rfl (Fin.zero_le _) h'
    · exact (misses_crossing_two hc).mono subset_rfl h' (Fin.le_last _)
  level j := misses_critical hc (hβ j)

end IsSelection

variable {l l' n : ℕ} {k k' : Fin 3 → ℕ}

/-- The cubic function with coefficients that depend on parameters. -/
def profile (c b : (Fin (l + 1) → ℝ) → ℝ) (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  cubic (c q.2) (b q.2) q.1

/-- The profile is smooth. -/
theorem contDiff_profile {c b : (Fin (l + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ c)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (profile c b) :=
  (((contDiff_fst.pow 2).add ((hc.comp contDiff_snd).mul (contDiff_fst.pow 3))).add
    ((hb.comp contDiff_snd).mul contDiff_fst)).sub contDiff_const

/-- The derivative of the profile. -/
theorem deriv_profile (c b : (Fin (l + 1) → ℝ) → ℝ) (x : ℝ) (s : Fin (l + 1) → ℝ) :
    deriv (fun x => profile c b (x, s)) x = 2 * x + c s * (3 * x ^ 2) + b s := by
  have h := ((((hasDerivAt_id x).pow 2).add (((hasDerivAt_id x).pow 3).const_mul (c s))).add
    ((hasDerivAt_id x).const_mul (b s))).sub_const 1
  exact h.deriv.trans (by simp)

/-- The numbers of the intervals. -/
abbrev length (n : ℕ) : Fin 3 → ℕ := ![4, 2, n]

/-- The intervals of all directions; the last has the standard ones. -/
def intervals (n l : ℕ) : ∀ i : Fin 3, IntSimplex (length n i) l
  | 0 => .constant crossLeft crossRight crossLeft_lt crossLeft_mono crossRight_mono
  | 1 => .constant levelLeft levelRight levelLeft_lt levelLeft_mono levelRight_mono
  | 2 => HigherTangle.standardIntervals n l

/-- The intervals are bounded. -/
theorem intervals_bounds (i : Fin 3) (j : Fin (length n i + 1)) (s : ExtSimplex l) :
    -3 ≤ (intervals n l i).a j s ∧ (intervals n l i).b j s ≤ 4 * n + 3 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  match i with
  | 0 => exact ⟨crossLeft_mono (Fin.zero_le j), (crossRight_mono (Fin.le_last j)).trans
      (show (3 : ℝ) ≤ _ by linarith)⟩
  | 1 => exact ⟨levelLeft_mono (Fin.zero_le j), (levelRight_mono (Fin.le_last j)).trans
      (show (11 / 4 : ℝ) ≤ _ by linarith)⟩
  | 2 =>
    change Fin (n + 1) at j
    change -3 ≤ 4 * ((j : ℕ) : ℝ) - 3 ∧ 4 * ((j : ℕ) : ℝ) - 1 ≤ 4 * n + 3
    have hj : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Fin.is_le j
    have h₀ : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

variable {c b : (Fin (l + 1) → ℝ) → ℝ} {g : ∀ i, Fin (k i + 1) →o Fin (length n i + 1)}

/-- The times over the cubic function are independent at selected cuts. -/
theorem isTimeMap_profile (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1)) :
    IsTimeMap (fun i => (intervals n l i).reindex (g i)) (profileTime (profile c b))
      univ := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine isTimeMap_profileTime (R := 4 * n + 70) (contDiff_profile hc hb)
    (fun i s => ⟨?_, ?_⟩) (fun s x hx => ?_) (fun j s x ha hb₁ hx => ?_)
    fun j s x _ ha hb₁ hd => ?_
  · exact le_trans (by linarith) (intervals_bounds i (g i 0) s).1
  · exact (intervals_bounds i (g i (Fin.last _)) s).2.trans (by linarith)
  · have h₀ : -3 < x / 2 := (crossLeft_mono (Fin.zero_le (g 0 0))).trans_lt hx.1
    have h₁ : x / 2 < 3 := hx.2.trans_le (crossRight_mono (Fin.le_last (g 0 (Fin.last _))))
    have hx' : |x| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have h₂ : |c s.1 * x ^ 3| ≤ 2 / 9 * 6 ^ 3 := by
      rw [abs_mul, abs_pow]
      gcongr
      exact (h s.1).abs_left
    have h₃ : |b s.1 * x| ≤ 2 * 6 := by
      rw [abs_mul]
      gcongr
      exact (h s.1).abs_right
    have h₄ := neg_le_of_abs_le h₂
    have h₅ := neg_le_of_abs_le h₃
    change _ ≤ x ^ 2 + c s.1 * x ^ 3 + b s.1 * x - 1
    nlinarith [sq_nonneg x]
  · exact ((h s.1).cross j x ⟨ha, hb₁⟩).elim hx.1.not_gt hx.2.not_gt
  · rw [deriv_profile] at hd
    exact ((h s.1).level j x hd).elim ha.not_gt hb₁.not_gt

/-- **The surface over the cubic function, times a line,** cut at selected intervals. -/
def plane (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1)) : FramedTuple 1 k l :=
  flatPlane (isTimeMap_profile hc hb h)

/-- The faces select cuts. -/
theorem plane_reindex (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1)) (e : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    {g' : ∀ i, Fin (k' i + 1) →o Fin (length n i + 1)}
    (h' : ∀ s, IsSelection (c s) (b s) (g' 0) (g' 1)) (he : ∀ i, (g i).comp (e i) = g' i) :
    (plane hc hb h).reindex e = plane hc hb h' := by
  obtain rfl : (fun i => (g i).comp (e i)) = g' := funext he
  exact flatPlane_reindex _ e _

/-- Restriction of the parameters. -/
theorem plane_spatial (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1)) (f : Fin (l' + 1) →o Fin (l + 1))
    {c' b' : (Fin (l' + 1) → ℝ) → ℝ} (hc' : ContDiff ℝ ∞ c') (hb' : ContDiff ℝ ∞ b')
    (h' : ∀ s, IsSelection (c' s) (b' s) (g 0) (g 1))
    (e : ∀ s : ExtSimplex l', c (ExtSimplex.map f s).1 = c' s.1)
    (e' : ∀ s : ExtSimplex l', b (ExtSimplex.map f s).1 = b' s.1) :
    (plane hc hb h).spatial f = plane hc' hb' h' := by
  have hI : (fun i => ((intervals n l i).reindex (g i)).spatial f) =
      fun i => (intervals n l' i).reindex (g i) := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  refine (flatPlane_spatial (isTimeMap_profile hc hb h) f
    (IsTimeMap.spatial (isTimeMap_profile hc hb h) f)).trans
      (flatPlane_congr _ _ hI fun u s => ?_)
  change profileTime (profile c b) (u, (ExtSimplex.map f s).1) = _
  simp only [profileTime, profile, e, e']

/-- Without critical points over the box the cuts of the second direction can be moved. -/
theorem isIdle_one (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1))
    (h₁ : ∀ s, Misses (c s) (b s) (crossing (g 0 0) (g 0 (Fin.last _)) ∩ critical (c s) (b s))
      (g 1 0) (g 1 (Fin.last _))) :
    (planeTuple (isTimeMap_profile hc hb h)).IsIdle 1 := by
  intro q hq w
  obtain ⟨h₂, h₃, -⟩ := flatTime_profileTime_mem_boxFamily.1 hq.2
  refine exists_fderiv_profileTime_of_deriv (contDiff_profile hc hb)
    (or_iff_not_imp_left.2 fun hy hd => ?_) w
  rw [not_not] at hy
  rw [deriv_profile] at hd
  rw [hy, zero_pow two_ne_zero, zero_add] at h₃
  exact (h₁ q.2.1 (q.1 0) ⟨⟨h₂.1.le, h₂.2.le⟩, hd⟩).elim h₃.1.not_gt h₃.2.not_gt

/-- When the function takes no values in the box, the cuts of the first direction can be moved. -/
theorem isIdle_zero (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ s, IsSelection (c s) (b s) (g 0) (g 1))
    (h₁ : ∀ s, Misses (c s) (b s) (crossing (g 0 0) (g 0 (Fin.last _)))
      (g 1 0) (g 1 (Fin.last _))) :
    (planeTuple (isTimeMap_profile hc hb h)).IsIdle 0 := by
  intro q hq w
  obtain ⟨h₂, h₃, -⟩ := flatTime_profileTime_mem_boxFamily.1 hq.2
  obtain ⟨v, hv⟩ := exists_fderiv_profileTime (contDiff_profile hc hb) (u := q.1)
    (fun hy => by
      rw [hy, zero_pow two_ne_zero, zero_add] at h₃
      exact (h₁ q.2.1 (q.1 0) ⟨h₂.1.le, h₂.2.le⟩).elim h₃.1.not_gt h₃.2.not_gt) q.2.1 w
  exact ⟨v, fun j _ => congrFun hv j⟩

end Supplements.CubicPlane

import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Closure.Planar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Schedules of levels

A schedule runs smoothly through finitely many values, resting at each for a moment. A bumped
level is constant but for plateaus of prescribed values about finitely many places; the
combinations of two bumped levels on the same places are bumped levels.

## Main definitions

* `bumpLevel`, `schedule`.
-/

noncomputable section

open Set Function Finset
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon.Sweep

variable {r p x : ℝ}

/-- The level that is `ℓ₀` but for a plateau of the value `ℓ p` about each place `p` in `S`. -/
def bumpLevel (S : Finset ℝ) (r ℓ₀ : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ℓ₀ + ∑ p ∈ S, (ℓ p - ℓ₀) * Knot.plateau r (2 * r) (x - p)

variable {S : Finset ℝ} {ℓ₀ ℓ₀' : ℝ} {ℓ ℓ' : ℝ → ℝ}

theorem contDiff_bumpLevel : ContDiff ℝ ∞ (bumpLevel S r ℓ₀ ℓ) :=
  contDiff_const.add (ContDiff.sum fun _ _ => contDiff_const.mul
    ((Knot.contDiff_plateau r (2 * r)).comp (contDiff_id.sub contDiff_const)))

theorem bumpLevel_eq_const (h : ∀ p ∈ S, ℓ p = ℓ₀) : bumpLevel S r ℓ₀ ℓ x = ℓ₀ := by
  simp only [bumpLevel, add_eq_left]
  exact sum_eq_zero fun p hp => by simp [h p hp]

theorem bumpLevel_combination (v : ℝ) :
    bumpLevel S r ℓ₀ ℓ x + v * (bumpLevel S r ℓ₀' ℓ' x - bumpLevel S r ℓ₀ ℓ x) =
      bumpLevel S r (ℓ₀ + v * (ℓ₀' - ℓ₀)) (fun p => ℓ p + v * (ℓ' p - ℓ p)) x := by
  simp only [bumpLevel]
  rw [show ∀ a b c d : ℝ, a + b + v * (c + d - (a + b)) = a + v * (c - a) + (b + v * (d - b)) from
    fun a b c d => by ring, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p _ => by ring

/-- Away from all places the level is the base value. -/
theorem bumpLevel_eq_base (hr : 0 < r) (h : ∀ p ∈ S, 2 * r ≤ |x - p|) :
    bumpLevel S r ℓ₀ ℓ x = ℓ₀ := by
  simp only [bumpLevel, add_eq_left]
  exact sum_eq_zero fun p hp => by rw [Knot.plateau_eq_zero hr.le (by linarith) (h p hp), mul_zero]

/-- Near one place only its plateau is seen. -/
theorem bumpLevel_eq_single (hr : 0 < r) (hS : (S : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q|)
    (hp : p ∈ S) (h : |x - p| ≤ 2 * r) :
    bumpLevel S r ℓ₀ ℓ x = ℓ₀ + (ℓ p - ℓ₀) * Knot.plateau r (2 * r) (x - p) := by
  simp only [bumpLevel, add_right_inj]
  refine sum_eq_single p (fun q hq hqp => ?_) fun h' => absurd hp h'
  rw [Knot.plateau_eq_zero hr.le (by linarith) ?_, mul_zero]
  have := hS (mem_coe.2 hp) (mem_coe.2 hq) hqp.symm
  linarith [abs_sub_le p x q, abs_sub_comm p x]

/-- Within `r` of a place the level is the value there. -/
theorem bumpLevel_eq_value (hr : 0 < r) (hS : (S : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q|)
    (hp : p ∈ S) (h : |x - p| ≤ r) : bumpLevel S r ℓ₀ ℓ x = ℓ p := by
  rw [bumpLevel_eq_single hr hS hp (h.trans (by linarith)),
    Knot.plateau_eq_one hr.le (by linarith) h]
  ring

/-- A bumped level stays in an interval with its values. -/
theorem bumpLevel_mem_Icc (hr : 0 < r) (hS : (S : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q|)
    {m M : ℝ} (h₀ : ℓ₀ ∈ Set.Icc m M) (h : ∀ p ∈ S, ℓ p ∈ Set.Icc m M) (x : ℝ) :
    bumpLevel S r ℓ₀ ℓ x ∈ Set.Icc m M := by
  by_cases hnear : ∃ p ∈ S, |x - p| ≤ 2 * r
  · obtain ⟨p, hp, hxp⟩ := hnear
    rw [bumpLevel_eq_single hr hS hp hxp]
    have ht : Knot.plateau r (2 * r) (x - p) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    obtain ⟨h₁, h₂⟩ := h p hp
    constructor <;>
      nlinarith [h₀.1, h₀.2, mul_le_mul_of_nonneg_left h₁ ht.1,
        mul_le_mul_of_nonneg_left h₂ ht.1,
        mul_le_mul_of_nonneg_left h₀.1 (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.2 ht.2)]
  · push Not at hnear
    rwa [bumpLevel_eq_base hr fun p hp => (hnear p hp).le]

/-- The path through the values `P 0, …, P N`, at `P k` at the time `k / N`. -/
def schedule (N : ℕ) (P : ℕ → ℝ) (s : ℝ) : ℝ :=
  P 0 + ∑ k ∈ range N, smoothTransition (N * s - k) * (P (k + 1) - P k)

variable {N : ℕ} {s : ℝ}

theorem contDiff_schedule (P : ℕ → ℝ) : ContDiff ℝ ∞ (schedule N P) :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      contDiff_const)

theorem contDiff_uncurry_schedule {P : ℕ → ℝ → ℝ} (hP : ∀ k ≤ N, ContDiff ℝ ∞ (P k)) :
    ContDiff ℝ ∞ (uncurry fun s x => schedule N (fun k => P k x) s) :=
  ((hP 0 N.zero_le).comp contDiff_snd).add (ContDiff.sum fun _ hk =>
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
      (((hP _ (mem_range.1 hk)).comp contDiff_snd).sub
        ((hP _ (mem_range.1 hk).le).comp contDiff_snd)))

theorem sum_range_schedule (P : ℕ → ℝ) {k : ℕ} (h₁ : (k : ℝ) ≤ N * s) (h₂ : N * s ≤ k + 1)
    (n : ℕ) :
    P 0 + ∑ j ∈ range n, smoothTransition (N * s - j) * (P (j + 1) - P j) =
      if n ≤ k then P n else P k + smoothTransition (N * s - k) * (P (k + 1) - P k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    rcases lt_trichotomy n k with hnk | rfl | hnk
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
      rw [if_pos hnk.le, if_pos (show n + 1 ≤ k by omega),
        smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hnk
      rw [if_neg (by omega), if_neg (by omega),
        smoothTransition.zero_of_nonpos (show (N : ℝ) * s - n ≤ 0 by linarith)]
      ring

/-- In one stretch of time the path goes straight from one value to the next. -/
theorem schedule_eq_step (P : ℕ → ℝ) {k : ℕ} (hk : k < N) (h₁ : (k : ℝ) / N ≤ s)
    (h₂ : s ≤ (k + 1) / N) :
    schedule N P s = P k + smoothTransition (N * s - k) * (P (k + 1) - P k) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [div_le_iff₀ hN] at h₁
  rw [le_div_iff₀ hN] at h₂
  rw [schedule, sum_range_schedule P (k := k) (by linarith) (by linarith) N, if_neg (by omega)]

theorem schedule_of_nonpos (P : ℕ → ℝ) (hs : s ≤ 0) : schedule N P s = P 0 := by
  simp only [schedule, add_eq_left]
  refine sum_eq_zero fun k _ => ?_
  rw [smoothTransition.zero_of_nonpos ?_, zero_mul]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem schedule_of_one_le (P : ℕ → ℝ) (hs : 1 ≤ s) : schedule N P s = P N := by
  have : ∀ n ≤ N, P 0 + ∑ j ∈ range n, smoothTransition (N * s - j) * (P (j + 1) - P j) = P n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
      rw [sum_range_succ, ← add_assoc, ih (by omega), smoothTransition.one_of_one_le
        (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])]
      ring
  exact this N le_rfl

theorem smoothTransition_ne_half {x : ℝ} (h : x ≠ 1 / 2) : smoothTransition x ≠ 1 / 2 := by
  intro hx
  rcases h.lt_or_gt with h' | h'
  · exact (smoothTransition_lt_half h').ne hx
  rcases le_or_gt 1 x with h₁ | h₁
  · rw [smoothTransition.one_of_one_le h₁] at hx
    norm_num at hx
  · have := smoothTransition_strictMonoOn (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      ⟨by linarith, h₁.le⟩ h'
    rw [smoothTransition_half, hx] at this
    exact lt_irrefl _ this

end Canon.Sweep

end

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lifts of a twist with given times

A lift of an angle that is a whole number of turns only at given times, a turn more at each, is
compared with another one with the same times: both are on the same side of every multiple of a
turn, and so are all their combinations. So one can be moved to the other without moving the
times.

## Main definitions

* `Canon.Flyping.IsTwistLift`

## Main results

* `Canon.Flyping.IsTwistLift.combination`
-/

open Set Real

namespace Canon.Flyping

/-- A function that gains the same in every period gains as much in each. -/
theorem add_intCast_of_add_one {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, f (x + 1) = f x + a) (y : ℝ)
    (N : ℤ) : f (y + N) = f y + N * a := by
  have hp : Function.Periodic (fun x => f x - a * x) 1 := fun x => by simp only [h]; ring
  have := hp.int_mul N y
  simp only [mul_one] at this
  linarith

/-- A lift of an angle in `[0, 1]` that is a whole number of turns exactly at the times `z i`,
`i ≤ n`, where it is `i` turns, starts inside the turn before and gains `n + 1` turns in a
period. -/
structure IsTwistLift (n : ℕ) (z : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  add_one : ∀ x, f (x + 1) = f x + 2 * π * (n + 1)
  start : f 0 ∈ Ioo (-(2 * π)) 0
  value : ∀ i ≤ n, f (z i) = 2 * π * i
  whole : ∀ x ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, f x = 2 * π * k → ∃ i ≤ n, x = z i

namespace IsTwistLift

variable {n : ℕ} {z : ℕ → ℝ} {f g : ℝ → ℝ}

/-- A lift cannot leave the turn it is in between two of its times. -/
theorem mem_Ioo_of_forall_ne (hf : IsTwistLift n z f) {a b x : ℝ} {k : ℤ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hx : x ∈ Ioo a b) (hfree : ∀ i ≤ n, z i ∉ Ioo a b)
    (hlo : f a ∈ Ico (2 * π * k) (2 * π * (k + 1)))
    (hhi : f b ∈ Ioc (2 * π * k) (2 * π * (k + 1))) :
    f x ∈ Ioo (2 * π * k) (2 * π * (k + 1)) := by
  have hne : ∀ y ∈ Ioo a b, ∀ m : ℤ, f y ≠ 2 * π * m := fun y hy m h => by
    obtain ⟨i, hi, rfl⟩ := hf.whole y ⟨by linarith [hy.1], by linarith [hy.2]⟩ m h
    exact hfree i hi hy
  constructor
  · by_contra hle
    have hlt : f x < 2 * π * k := (not_lt.1 hle).lt_of_ne (hne x hx k)
    obtain ⟨y, hy, e⟩ := intermediate_value_Ioo hx.2.le hf.continuous.continuousOn ⟨hlt, hhi.1⟩
    exact hne y ⟨hx.1.trans hy.1, hy.2⟩ k e
  · by_contra hle
    have hlt : 2 * π * (k + 1 : ℤ) < f x :=
      (show 2 * π * ((k + 1 : ℤ) : ℝ) ≤ f x by push_cast; exact not_lt.1 hle).lt_of_ne
        (hne x hx _).symm
    obtain ⟨y, hy, e⟩ := intermediate_value_Ioo hx.1.le hf.continuous.continuousOn
      ⟨show f a < 2 * π * ((k + 1 : ℤ) : ℝ) by push_cast; exact hlo.2, hlt⟩
    exact hne y ⟨hy.1, hy.2.trans hx.2⟩ _ e

/-- At each time of `[0, 1]` a lift is at a known number of turns or inside a known turn. -/
theorem exists_position (hf : IsTwistLift n z f) (hz : ∀ i ≤ n, z i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i < n, z i < z (i + 1)) (hg : IsTwistLift n z g) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℤ, (f x = 2 * π * k ∧ g x = 2 * π * k) ∨
      (f x ∈ Ioo (2 * π * k) (2 * π * (k + 1)) ∧ g x ∈ Ioo (2 * π * k) (2 * π * (k + 1))) := by
  have key : ∀ a b, a ≤ b → b ≤ n → z a ≤ z b := fun a b hab hb => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (ih (by omega)).trans (hmono b (by omega)).le
  have hfree : ∀ i < n, ∀ l ≤ n, z l ∉ Ioo (z i) (z (i + 1)) := fun i hi l hl h => by
    rcases Nat.lt_or_ge l (i + 1) with e | e
    · linarith [key l i (by omega) hi.le, h.1]
    · linarith [key (i + 1) l e hl, h.2]
  have hle : ∀ l ≤ n, z 0 ≤ z l ∧ z l ≤ z n := fun l hl =>
    ⟨key 0 l (Nat.zero_le l) hl, key l n hl le_rfl⟩
  have h2 : 0 < 2 * π := two_pi_pos
  by_cases hex : ∃ i ≤ n, x = z i
  · obtain ⟨i, hi, rfl⟩ := hex
    exact ⟨i, .inl ⟨by simp [hf.value i hi], by simp [hg.value i hi]⟩⟩
  push Not at hex
  -- the last of the times before `x`, if there is one
  rcases lt_trichotomy x (z 0) with h0 | h0 | h0
  · refine ⟨-1, .inr ?_⟩
    have key : ∀ {h : ℝ → ℝ}, IsTwistLift n z h →
        h x ∈ Ioo (2 * π * ((-1 : ℤ) : ℝ)) (2 * π * (((-1 : ℤ) : ℝ) + 1)) := fun {h} hh => by
      rcases hx.1.eq_or_lt with rfl | hx0
      · simpa using hh.start
      refine hh.mem_Ioo_of_forall_ne le_rfl (hz 0 n.zero_le).2.le ⟨hx0, h0⟩
        (fun l hl hm => by linarith [(hle l hl).1, hm.2]) ?_ ?_
      · exact ⟨by simpa using hh.start.1.le, by simpa using hh.start.2⟩
      · rw [hh.value 0 n.zero_le]
        constructor <;> simp [h2]
    exact ⟨key hf, key hg⟩
  · exact absurd h0 (hex 0 n.zero_le)
  rcases lt_trichotomy x (z n) with hn | hn | hn
  · classical
    have hP : ∃ i, z i < x ∧ i < n ∧ x < z (i + 1) := by
      by_contra hnone
      push Not at hnone
      have : ∀ i ≤ n, z i < x := fun i => by
        induction i with
        | zero => exact fun _ => h0
        | succ i ih =>
          exact fun hi => (hnone i (ih (by omega)) (by omega)).lt_of_ne (hex _ hi).symm
      linarith [this n le_rfl]
    obtain ⟨i, hi0, hin, hi1⟩ := hP
    refine ⟨i, .inr ?_⟩
    have key : ∀ {h : ℝ → ℝ}, IsTwistLift n z h →
        h x ∈ Ioo (2 * π * ((i : ℤ) : ℝ)) (2 * π * (((i : ℤ) : ℝ) + 1)) := fun {h} hh => by
      refine hh.mem_Ioo_of_forall_ne (hz i hin.le).1.le (hz _ hin).2.le ⟨hi0, hi1⟩
        (fun l hl => hfree i hin l hl) ?_ ?_
      · rw [hh.value i hin.le]
        push_cast
        constructor <;> nlinarith
      · rw [hh.value _ hin]
        push_cast
        constructor <;> nlinarith
    exact ⟨key hf, key hg⟩
  · exact absurd hn (hex n le_rfl)
  · refine ⟨n, .inr ?_⟩
    have key : ∀ {h : ℝ → ℝ}, IsTwistLift n z h →
        h x ∈ Ioo (2 * π * ((n : ℤ) : ℝ)) (2 * π * (((n : ℤ) : ℝ) + 1)) := fun {h} hh => by
      have h1 : h 1 = h 0 + 2 * π * (n + 1) := by simpa using hh.add_one 0
      have hs := hh.start
      push_cast
      rcases hx.2.eq_or_lt with rfl | hx1
      · constructor <;> nlinarith [hs.1, hs.2]
      have := hh.mem_Ioo_of_forall_ne (k := n) (hz n le_rfl).1.le le_rfl ⟨hn, hx1⟩
        (fun l hl hm => by linarith [(hle l hl).2, hm.1]) (by
          rw [hh.value n le_rfl]; push_cast; constructor <;> nlinarith)
        (by push_cast; constructor <;> nlinarith [hs.1, hs.2])
      exact_mod_cast this
    exact ⟨key hf, key hg⟩

/-- Every combination of two lifts with the same times is such a lift, so the times at which it
is a whole number of turns do not move. -/
theorem combination (hf : IsTwistLift n z f) (hg : IsTwistLift n z g)
    (hz : ∀ i ≤ n, z i ∈ Ioo (0 : ℝ) 1) (hmono : ∀ i < n, z i < z (i + 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTwistLift n z fun x => (1 - u) * f x + u * g x where
  continuous := (continuous_const.mul hf.continuous).add (continuous_const.mul hg.continuous)
  add_one x := by simp only [hf.add_one, hg.add_one]; ring
  start := convex_Ioo (-(2 * π)) 0 hf.start hg.start (by linarith [hu.2]) hu.1 (by ring)
  value i hi := by simp only [hf.value i hi, hg.value i hi]; ring
  whole x hx m hm := by
    obtain ⟨k, ⟨hfk, -⟩ | ⟨hfk, hgk⟩⟩ := hf.exists_position hz hmono hg hx
    · exact hf.whole x hx k hfk
    · have h := convex_Ioo (2 * π * (k : ℝ)) (2 * π * (k + 1)) hfk hgk (a := 1 - u) (b := u)
        (by linarith [hu.2]) hu.1 (by ring)
      simp only [smul_eq_mul, hm] at h
      have h1 : (k : ℤ) < m := by
        exact_mod_cast lt_of_mul_lt_mul_left h.1 two_pi_pos.le
      have h2 : m < k + 1 := by
        exact_mod_cast (lt_of_mul_lt_mul_left h.2 two_pi_pos.le : (m : ℝ) < k + 1)
      omega

end IsTwistLift

end Canon.Flyping

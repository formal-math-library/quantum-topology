/-
Closed curves without the part between two times.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.RelSeries
import Mathlib.Tactic.LinearCombination

/-!
# Cutting parts off a closed curve

A closed curve is given by its points at all times, with period one.  When it comes back to one of
its points after a part of the period, this part can be cut off.  The rest is run through at
constant speed, so that cutting off a part and then the rest of a larger part is the same as cutting
off the larger part at once.

## Main definitions

* `Teichmuller.cutLoop c s t`: the closed curve `c` without its part between `s` and `t`.
* `Teichmuller.cutArc c s t`: the arc `c` without its part between `s` and `t`.

## Main results

* `Teichmuller.cutLoop_cutLoop`: cutting off a part in two steps.
* `Teichmuller.length_le_ncard_doubleTimes`: the number of cuts is at most the number of double
  points.
* `RelSeries.longest_induction`: induction along a longest sequence of steps.
-/

open Set
open scoped SetRel

/-- **Induction along a longest sequence of steps.**  No step of the sequence is made of two. -/
theorem RelSeries.longest_induction {α : Type*} {r : SetRel α α} {K : α → Prop}
    {Q : ℕ → α → Prop} (hK : ∀ a b, K a → a ~[r] b → K b)
    (h0 : ∀ a, K a → (∀ b, ¬ a ~[r] b) → Q 0 a)
    (h1 : ∀ n a b, K a → a ~[r] b → (∀ d, a ~[r] d → ¬ d ~[r] b) → Q n b → Q (n + 1) a)
    (p : RelSeries r) (hp : K p.head)
    (hmax : ∀ q : RelSeries r, q.head = p.head → q.length ≤ p.length) : Q p.length p.head := by
  induction p using RelSeries.inductionOn with
  | singleton a =>
    refine h0 a hp fun b hb => ?_
    have := hmax (cons (singleton r b) a (by rwa [head_singleton])) (head_cons _ _ _)
    rw [cons_length] at this
    exact absurd this (Nat.not_succ_le_zero _)
  | cons p a hap ih =>
    rw [cons_length, head_cons] at *
    refine h1 _ _ _ hp hap (fun d had hdp => ?_) (ih (hK _ _ hp hap) fun q hq => ?_)
    · have := hmax (cons (cons p d hdp) a (by rwa [head_cons])) (head_cons _ _ _)
      rw [cons_length, cons_length] at this
      omega
    · have := hmax (cons q a (by rwa [hq])) (head_cons _ _ _)
      rw [cons_length] at this
      omega

namespace Teichmuller

variable {X : Type*} {s t : ℝ}

/-- The time of the closed curve without its part between `s` and `t`: it starts at `t`, runs at
constant speed and jumps over the part once in every period. -/
noncomputable def cutTime (s t u : ℝ) : ℝ := ⌊u⌋ + (t + (1 - (t - s)) * Int.fract u)

/-- The closed curve `c` without its part between the times `s` and `t`. -/
noncomputable def cutLoop (c : ℝ → X) (s t u : ℝ) : X := c (cutTime s t u)

/-- The arc `c` over `[0, 1]` without its part between the times `s` and `t`, run through at
constant speed. -/
noncomputable def cutArc (c : ℝ → X) (s t u : ℝ) : X :=
  c (if (1 - (t - s)) * u ≤ s then (1 - (t - s)) * u else (1 - (t - s)) * u + (t - s))

theorem cutTime_add_one (s t u : ℝ) : cutTime s t (u + 1) = cutTime s t u + 1 := by
  simp only [cutTime, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]
  ring

theorem cutTime_eq {n : ℤ} {u : ℝ} (h : u ∈ Ico (n : ℝ) (n + 1)) :
    cutTime s t u = n + (t + (1 - (t - s)) * (u - n)) := by
  have h1 : ⌊u⌋ = n := Int.floor_eq_iff.2 h
  rw [cutTime, Int.fract, h1]

theorem cutTime_lt_cutTime (hst : s < t) (hts : t < s + 1) {u v : ℝ} (h : u < v) :
    cutTime s t u < cutTime s t v := by
  have hu := Int.fract_lt_one u
  have hv := Int.fract_nonneg v
  have hl : 0 < 1 - (t - s) := by linarith
  rcases (Int.floor_mono h.le).eq_or_lt with e | e
  · have h1 : Int.fract u < Int.fract v := by
      rw [Int.fract, Int.fract, e]
      linarith
    rw [cutTime, cutTime, e]
    linarith [mul_lt_mul_of_pos_left h1 hl]
  · have h1 : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast e
    rw [cutTime, cutTime]
    nlinarith

/-- **Cutting in two steps.**  A part between `s` and `t` is cut off by cutting off a smaller part
first, and then the rest of the part. -/
theorem cutLoop_cutLoop (c : ℝ → X) {s' t' : ℝ} (h1 : s < s') (h3 : t' < t) (h4 : t < s + 1) :
    ∃ u v, u < v ∧ v < u + 1 ∧ cutLoop c s' t' u = c s ∧
      cutLoop c s' t' v = c t ∧ cutLoop (cutLoop c s' t') u v = cutLoop c s t := by
  set l := 1 - (t' - s') with hl'
  have hl : 0 < l := by linarith
  have hv0 : 0 < (t - t') / l := div_pos (by linarith) hl
  have hu1 : (s + 1 - t') / l < 1 := (div_lt_one hl).2 (by linarith)
  have hv1 : (t - t') / l < (s + 1 - t') / l := div_lt_div_of_pos_right (by linarith) hl
  have e1 : l * ((t - t') / l) = t - t' := mul_div_cancel₀ _ hl.ne'
  have e2 : l * ((s + 1 - t') / l) = s + 1 - t' := mul_div_cancel₀ _ hl.ne'
  refine ⟨(s + 1 - t') / l - 1, (t - t') / l, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [cutLoop, cutTime_eq (n := -1) ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    rw [sub_neg_eq_add, sub_add_cancel, ← hl', e2]
    congr 1
    ring
  · rw [cutLoop, cutTime_eq (n := 0) ⟨by simpa using hv0.le, by push_cast; linarith⟩]
    push_cast
    rw [sub_zero, ← hl', e1]
    congr 1
    ring
  · funext w
    have hw0 := Int.fract_nonneg w
    have hw1 := Int.fract_lt_one w
    have h5 : 0 < 1 - ((t - t') / l - ((s + 1 - t') / l - 1)) := by linarith
    have h6 := mul_lt_mul_of_pos_left hw1 h5
    have h7 := mul_nonneg h5.le hw0
    rw [cutLoop, cutLoop, cutLoop, cutTime_eq (n := ⌊w⌋)]
    · congr 1
      rw [cutTime, cutTime, ← hl']
      linear_combination e1 * (1 - Int.fract w) + e2 * Int.fract w
    · rw [cutTime]
      exact ⟨by linarith, by linarith⟩

/-- The pairs of times of one period at which a closed curve is at the same point. -/
def doubleTimes (c : ℝ → X) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 1 ∧ p.2 ∈ Ico 0 1 ∧ p.1 ≠ p.2 ∧ c p.1 = c p.2}

/-- **Cutting removes a double point.** -/
theorem ncard_doubleTimes_cutLoop_lt {c : ℝ → X} (hc : Function.Periodic c 1)
    (hfin : (doubleTimes c).Finite) (hst : s < t) (hts : t < s + 1) (he : c s = c t) :
    (doubleTimes (cutLoop c s t)).Finite ∧
      (doubleTimes (cutLoop c s t)).ncard < (doubleTimes c).ncard := by
  have hfr : ∀ x, c (Int.fract x) = c x := fun x => by
    rw [Int.fract, ← mul_one (⌊x⌋ : ℝ), hc.sub_int_mul_eq]
  have hI : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  -- times that differ by less than a period
  have hne : ∀ x y : ℝ, x < y → y < x + 1 → Int.fract x ≠ Int.fract y := fun x y h1 h2 e => by
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e
    have h3 : (n : ℝ) < 0 := by linarith
    have h4 : (-1 : ℝ) < n := by linarith
    norm_cast at h3 h4
    omega
  have hcut : ∀ u ∈ Ico (0 : ℝ) 1, cutTime s t u ∈ Ico t (s + 1) := fun u hu => by
    have hl : 0 < 1 - (t - s) := by linarith
    rw [cutTime_eq (n := 0) (by simpa using hu)]
    push_cast
    constructor <;> nlinarith [hu.1, mul_lt_mul_of_pos_left hu.2 hl, mul_nonneg hl.le hu.1]
  have hinj : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1, u < v →
      Int.fract (cutTime s t u) ≠ Int.fract (cutTime s t v) := fun u hu v hv h =>
    hne _ _ (cutTime_lt_cutTime hst hts h) (by linarith [(hcut u hu).1, (hcut v hv).2])
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (Int.fract (cutTime s t p.1), Int.fract (cutTime s t p.2))
  have hinj' : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1,
      Int.fract (cutTime s t u) = Int.fract (cutTime s t v) → u = v := fun u hu v hv e =>
    (lt_trichotomy u v).elim (fun h => absurd e (hinj u hu v hv h)) fun h =>
      h.elim id fun h => absurd e.symm (hinj v hv u hu h)
  have hf : InjOn f (doubleTimes (cutLoop c s t)) := fun p hp q hq e =>
    Prod.ext (hinj' _ hp.1 _ hq.1 (congrArg Prod.fst e))
      (hinj' _ hp.2.1 _ hq.2.1 (congrArg Prod.snd e))
  have hm : MapsTo f (doubleTimes (cutLoop c s t))
      (doubleTimes c \ {(Int.fract s, Int.fract t)}) := fun p hp => by
    refine ⟨⟨hI _, hI _, fun e => hp.2.2.1 (hinj' _ hp.1 _ hp.2.1 e), ?_⟩, fun e => ?_⟩
    · exact (hfr _).trans (hp.2.2.2.trans (hfr _).symm)
    · have h1 := hcut _ hp.1
      exact hne s _ (hst.trans_le h1.1) h1.2 (congrArg Prod.fst e).symm
  have hmem : (Int.fract s, Int.fract t) ∈ doubleTimes c :=
    ⟨hI _, hI _, hne s t hst hts, by simpa only [hfr] using he⟩
  exact ⟨(hfin.sdiff).of_injOn hm hf, (ncard_le_ncard_of_injOn f hm hf hfin.sdiff).trans_lt
    (ncard_sdiff_singleton_lt_of_mem hmem hfin)⟩

/-- **The number of cuts is bounded** by the number of double points. -/
theorem length_le_ncard_doubleTimes {r : SetRel (ℝ → X) (ℝ → X)}
    (hr : ∀ c d, c ~[r] d → ∃ s t, s < t ∧ t < s + 1 ∧ c s = c t ∧ d = cutLoop c s t)
    (p : RelSeries r) (hp : Function.Periodic p.head 1) (hfin : (doubleTimes p.head).Finite) :
    p.length ≤ (doubleTimes p.head).ncard := by
  induction p using RelSeries.inductionOn with
  | singleton a => exact Nat.zero_le _
  | cons p a hap ih =>
    obtain ⟨s, t, hst, hts, he, e⟩ := hr _ _ hap
    rw [RelSeries.head_cons] at *
    rw [e] at ih
    obtain ⟨h1, h2⟩ := ncard_doubleTimes_cutLoop_lt hp hfin hst hts he
    rw [RelSeries.cons_length]
    exact (ih (fun u => by rw [cutLoop, cutTime_add_one, hp, cutLoop]) h1).trans_lt h2

end Teichmuller

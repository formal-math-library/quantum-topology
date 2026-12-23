/-
Arcs without the part between two times.
-/
import Canon.Lemmas.Teichmuller.CutLoop

/-!
# Cutting parts off an arc

An arc is given by its points over the unit interval.  When it comes back to one of its points, the
part in between can be cut off.  The rest is run through at constant speed, so that cutting off a
part and then the rest of a larger part is the same as cutting off the larger part at once.

## Main definition

* `Teichmuller.cutArcTime s t`: the times of the arc `Teichmuller.cutArc c s t`.

## Main results

* `Teichmuller.cutArc_cutArc`: cutting off a part in two steps.
* `Teichmuller.length_le_ncard_doubleTimes_of_cutArc`: the number of cuts is at most the number of
  double points.
-/

open Set
open scoped SetRel

noncomputable section

namespace Teichmuller

variable {X : Type*} {s t : ℝ}

/-- The time of the arc without its part between `s` and `t`: it runs over the unit interval at
constant speed and jumps over the part. -/
def cutArcTime (s t u : ℝ) : ℝ :=
  if (1 - (t - s)) * u ≤ s then (1 - (t - s)) * u else (1 - (t - s)) * u + (t - s)

theorem cutArc_eq (c : ℝ → X) (s t u : ℝ) : cutArc c s t u = c (cutArcTime s t u) :=
  rfl

theorem cutArcTime_lt_cutArcTime (hst : s < t) (hts : t < s + 1) {u v : ℝ} (h : u < v) :
    cutArcTime s t u < cutArcTime s t v := by
  have h1 := mul_lt_mul_of_pos_left h (show 0 < 1 - (t - s) by linarith)
  unfold cutArcTime
  split_ifs <;> linarith

theorem cutArcTime_mem_Ioo (hs : 0 < s) (hst : s < t) (ht : t < 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : cutArcTime s t u ∈ Ioo (0 : ℝ) 1 := by
  have hl : 0 < 1 - (t - s) := by linarith
  have h1 := mul_pos hl hu.1
  have h2 := mul_lt_mul_of_pos_left hu.2 hl
  unfold cutArcTime
  split_ifs <;> constructor <;> linarith

/-- **Cutting in two steps.**  A part between `s` and `t` is cut off by cutting off a smaller part
first, and then the rest of the part. -/
theorem cutArc_cutArc (c : ℝ → X) {s' t' : ℝ} (h0 : 0 < s) (h1 : s < s') (h2 : t' < t)
    (h3 : t < 1) :
    ∃ u v, 0 < u ∧ u < v ∧ v < 1 ∧ cutArc c s' t' u = c s ∧ cutArc c s' t' v = c t ∧
      cutArc (cutArc c s' t') u v = cutArc c s t := by
  set l := 1 - (t' - s') with hl'
  have hl : 0 < l := by linarith
  have e1 : l * (s / l) = s := mul_div_cancel₀ _ hl.ne'
  have e2 : l * ((t - (t' - s')) / l) = t - (t' - s') := mul_div_cancel₀ _ hl.ne'
  have hu : cutArcTime s' t' (s / l) = s := by
    rw [cutArcTime, ← hl', e1, if_pos h1.le]
  have hv : cutArcTime s' t' ((t - (t' - s')) / l) = t := by
    rw [cutArcTime, ← hl', e2, if_neg (by linarith), sub_add_cancel]
  refine ⟨s / l, (t - (t' - s')) / l, div_pos h0 hl, div_lt_div_of_pos_right (by linarith) hl,
    (div_lt_one hl).2 (by linarith), congrArg c hu, congrArg c hv, funext fun w => ?_⟩
  have e3 : l * (1 - ((t - (t' - s')) / l - s / l)) = 1 - (t - s) := by
    rw [mul_sub, mul_sub, e1, e2, mul_one, hl']
    ring
  have e4 : l * ((1 - ((t - (t' - s')) / l - s / l)) * w) = (1 - (t - s)) * w := by
    rw [← mul_assoc, e3]
  rw [cutArc_eq, cutArc_eq, cutArc_eq]
  congr 1
  have hiff : (1 - ((t - (t' - s')) / l - s / l)) * w ≤ s / l ↔ (1 - (t - s)) * w ≤ s := by
    rw [le_div_iff₀' hl, e4]
  rw [cutArcTime, cutArcTime, cutArcTime, ← hl']
  by_cases hw : (1 - (t - s)) * w ≤ s
  · rw [if_pos (hiff.2 hw), if_pos hw, e4, if_pos (hw.trans h1.le)]
  · rw [if_neg (hiff.not.2 hw), if_neg hw, mul_add, e4, mul_sub, e1, e2, if_neg (by linarith)]
    ring

/-- **Cutting removes a double point** of an arc. -/
theorem ncard_doubleTimes_cutArc_lt {c : ℝ → X} (hfin : (doubleTimes c).Finite) (hs : 0 < s)
    (hst : s < t) (ht : t < 1) (he : c s = c t) : (doubleTimes (cutArc c s t)).Finite ∧
      (doubleTimes (cutArc c s t)).ncard < (doubleTimes c).ncard := by
  have hl : 0 < 1 - (t - s) := by linarith
  have hmono : StrictMono (cutArcTime s t) := fun _ _ => cutArcTime_lt_cutArcTime hst (by linarith)
  have hI : ∀ u ∈ Ico (0 : ℝ) 1, cutArcTime s t u ∈ Ico (0 : ℝ) 1 ∧ cutArcTime s t u ≠ t := by
    intro u hu
    have h1 := mul_nonneg hl.le hu.1
    have h2 := mul_lt_mul_of_pos_left hu.2 hl
    unfold cutArcTime
    split_ifs <;> refine ⟨⟨?_, ?_⟩, fun h => ?_⟩ <;> linarith
  have hm : MapsTo (Prod.map (cutArcTime s t) (cutArcTime s t)) (doubleTimes (cutArc c s t))
      (doubleTimes c \ {(t, s)}) := fun p hp =>
    ⟨⟨(hI _ hp.1).1, (hI _ hp.2.1).1, hmono.injective.ne hp.2.2.1, hp.2.2.2⟩,
      fun e => (hI _ hp.1).2 (congrArg Prod.fst e)⟩
  have hinj := (hmono.injective.prodMap hmono.injective).injOn (s := doubleTimes (cutArc c s t))
  have hmem : (t, s) ∈ doubleTimes c :=
    ⟨⟨by linarith, ht⟩, ⟨hs.le, by linarith⟩, hst.ne', he.symm⟩
  exact ⟨hfin.sdiff.of_injOn hm hinj, (ncard_le_ncard_of_injOn _ hm hinj hfin.sdiff).trans_lt
    (ncard_sdiff_singleton_lt_of_mem hmem hfin)⟩

/-- **The number of cuts of an arc is bounded** by the number of double points. -/
theorem length_le_ncard_doubleTimes_of_cutArc {r : SetRel (ℝ → X) (ℝ → X)}
    (hr : ∀ c d, c ~[r] d → ∃ s t, 0 < s ∧ s < t ∧ t < 1 ∧ c s = c t ∧ d = cutArc c s t)
    (p : RelSeries r) (hfin : (doubleTimes p.head).Finite) :
    p.length ≤ (doubleTimes p.head).ncard := by
  induction p using RelSeries.inductionOn with
  | singleton a => exact Nat.zero_le _
  | cons p a hap ih =>
    obtain ⟨s, t, hs, hst, ht, he, e⟩ := hr _ _ hap
    rw [RelSeries.head_cons] at *
    rw [e] at ih
    obtain ⟨h1, h2⟩ := ncard_doubleTimes_cutArc_lt hfin hs hst ht he
    rw [RelSeries.cons_length]
    exact (ih h1).trans_lt h2

end Teichmuller

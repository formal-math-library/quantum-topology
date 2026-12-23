/-
Colours of two layers of intervals along a stack.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Column
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Naming
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Colours of intervals

The regions of the sheets of a stack carry intervals in two layers, one above the other, and `w`
marks some of them by parities, evenly round every curve.  The colour of an interval is that of
the cell below its region and the marks below it in the region.  An unmarked interval keeps its
colour straight on across a trace, and over to the twin when it is next to it.

## Main definitions

* `NormalSurfaces.Haken.layerSum`, `intervalColour`: the parity of a region, the colour.

## Main results

* `NormalSurfaces.Haken.intervalColour_straight_even`, `intervalColour_straight_odd`: straight on.
* `NormalSurfaces.Haken.intervalColour_jump`: over to the twin.
* `NormalSurfaces.Haken.intervalColour_reverse`: read backwards.
-/

namespace NormalSurfaces.Haken

variable (w : ℕ → ℕ → Bool → ZMod 2)

/-- The parity of the two layers of a region. -/
def layerSum (k h : ℕ) : ZMod 2 := w k h false + w k h true

/-- The colour of the interval of the layer `b` in the region `h` of the sheet `k`. -/
def intervalColour (T : ℕ) (u : ℕ → Bool) (k h : ℕ) (b : Bool) : ZMod 2 :=
  gapParity (layerSum w) T u k (h / 2) + if b then w k h false else 0

variable {w} {T : ℕ}

/-- Two neighbouring cells of a gap differ by the strip between them. -/
theorem gapParity_add_next (W : ℕ → ℕ → ZMod 2) {v : ℕ} (hv : v < T) (u : ℕ → Bool) (g : ℕ) :
    gapParity W T u g v + gapParity W T u g (v + 1) = stripParity W g v := by
  have h : stripsBetween W T g v (v + 1) = stripParity W g v := by
    rw [stripsBetween, Finset.sum_eq_single v (fun c _ hc => if_pos (by omega))
      fun hc => absurd (Finset.mem_range.2 hv) hc, if_neg (by omega)]
  rw [gapParity, gapParity, ← h, ← stripsBetween_add
    (a := Nat.count (fun i => u i = true) g) (b := v) (d := v + 1)]
  generalize pathParity W u g = p
  generalize stripsBetween W T g (Nat.count (fun i => u i = true) g) v = q
  generalize stripsBetween W T g v (v + 1) = r
  exact (by decide : ∀ p q r : ZMod 2, p + q + (p + (q + r)) = r) p q r

/-- **Straight on at a trace with the twin above.** -/
theorem intervalColour_straight_even {u : ℕ → Bool} {k c : ℕ} {b : Bool}
    (hlow : b = true → w k (2 * c) false = w k (2 * c + 1) false) :
    intervalColour w T u k (2 * c) b = intervalColour w T u k (2 * c + 1) b := by
  rw [intervalColour, intervalColour, show (2 * c + 1) / 2 = 2 * c / 2 by omega]
  cases b <;> simp [hlow]

variable {ι : Type*} {names : ι → ℕ → Bool} {n : ℕ}

/-- **Straight on at a trace with the twin below.** -/
theorem intervalColour_straight_odd (hW : IsEvenAtCurves (layerSum w) names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) {k c : ℕ} (hk : k < n)
    {s t : ι} (hc : Crosses (names s) (names t) k c) (u : ι) {b : Bool}
    (hself : w k (2 * c + 1) b = 0 ∧ w k (2 * c + 2) b = 0)
    (hhigh : b = false → w k (2 * c + 1) true = w k (2 * c + 2) true) :
    intervalColour w T (names u) k (2 * c + 1) b =
      intervalColour w T (names u) k (2 * c + 2) b := by
  have hcT : c < T := by
    have h₁ := Nat.count_monotone (fun i => names s i = true) hk.le
    have h₂ := Nat.count_monotone (fun i => names t i = true) hk.le
    simp only [hT] at h₁ h₂
    unfold Crosses at hc
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun hk0 => by
    subst hk0
    exact not_crosses_of_count_eq (by simp) c hc
  have hd := gapParity_add_next (layerSum w) hcT (names u) (j + 1)
  have h0 := hW s t j c hk hc
  rw [stripParity, Nat.add_sub_cancel] at hd
  rw [intervalColour, intervalColour, show (2 * c + 1) / 2 = c by omega,
    show (2 * c + 2) / 2 = c + 1 by omega]
  revert hd h0
  generalize gapParity (layerSum w) T (names u) (j + 1) c = p
  generalize gapParity (layerSum w) T (names u) (j + 1) (c + 1) = q
  simp only [layerSum]
  generalize w j (2 * c) false + w j (2 * c) true = a
  generalize w j (2 * c + 1) false + w j (2 * c + 1) true = a'
  obtain ⟨h₁, h₂⟩ := hself
  cases b
  · rw [h₁, h₂, hhigh rfl]
    generalize w (j + 1) (2 * c + 2) true = r
    revert p q a a' r
    decide
  · rw [h₁, h₂]
    generalize w (j + 1) (2 * c + 1) false = r
    generalize w (j + 1) (2 * c + 2) false = r'
    revert p q a a' r r'
    decide

/-- **Over to the twin**: an interval next to it keeps its colour, if the marks on both sides of
the trace agree. -/
theorem intervalColour_jump (hW : IsEvenAtCurves (layerSum w) names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) {k c h h' : ℕ} (hk : k + 1 < n)
    (hh : h = 2 * c ∨ h = 2 * c + 1) (hh' : h' = 2 * c + 1 ∨ h' = 2 * c + 2)
    {s t : ι} (hc : Crosses (names s) (names t) (k + 1) c) (u : ι) {b b' : Bool}
    (hbal : layerSum w k (2 * c) = layerSum w k (2 * c + 1))
    (hself : w k h b = 0) (htop : b = false → w k h true = 0)
    (hbottom : b' = true → w (k + 1) h' false = 0) :
    intervalColour w T (names u) k h b = intervalColour w T (names u) (k + 1) h' b' := by
  have hbounds : ∃ a a', stackHeight (names a) k ≤ 2 * c ∧
      2 * c + 1 ≤ stackHeight (names a') k := by
    have hc' := crosses_iff_two_mul_lt.1 hc
    by_cases hs : 2 * c < stackHeight (names s) k
    · exact ⟨t, s, not_lt.1 fun ht => hc' (iff_of_true hs ht), hs⟩
    · exact ⟨s, t, not_lt.1 hs, not_le.1 fun ht => hc' (iff_of_false hs (not_lt.2 ht))⟩
  obtain ⟨a, a', ha, ha'⟩ := hbounds
  have hcT : c < T := by
    have h₁ := Nat.count_monotone (fun i => names s i = true) hk.le
    have h₂ := Nat.count_monotone (fun i => names t i = true) hk.le
    simp only [hT] at h₁ h₂
    unfold Crosses at hc
    omega
  have hs := gapParity_succ hW hT (h := h) (show k < n by omega) (by omega) ⟨a, by omega⟩
    ⟨a', by omega⟩ u
  have hd := gapParity_add_next (layerSum w) hcT (names u) (k + 1)
  rw [stripParity, Nat.add_sub_cancel, hbal, CharTwo.add_self_eq_zero] at hd
  have hcell : gapParity (layerSum w) T (names u) (k + 1) ((h + 1) / 2) =
      gapParity (layerSum w) T (names u) (k + 1) (h' / 2) := by
    rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl
    · rw [show (2 * c + 1) / 2 = c by omega]
    · rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 2) / 2 = c + 1 by omega]
      exact CharTwo.add_eq_zero.1 hd
    · rw [show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) / 2 = c by omega]
      exact (CharTwo.add_eq_zero.1 hd).symm
    · rw [show 2 * c + 1 + 1 = 2 * c + 2 from rfl]
  have hleft : intervalColour w T (names u) k h b =
      gapParity (layerSum w) T (names u) k (h / 2) + layerSum w k h := by
    rw [intervalColour, layerSum]
    cases b <;> simp_all
  have hright : intervalColour w T (names u) (k + 1) h' b' =
      gapParity (layerSum w) T (names u) (k + 1) (h' / 2) := by
    rw [intervalColour]
    cases b' <;> simp_all
  rw [hleft, hright, ← hs, hcell]

/-- At the height of a name the colour is the sum along the name and the marks below. -/
theorem intervalColour_self (u : ℕ → Bool) (k : ℕ) (b : Bool) :
    intervalColour w T u k (stackHeight u k) b =
      pathParity (layerSum w) u k + if b then w k (stackHeight u k) false else 0 := by
  rw [intervalColour, gapParity, (stackHeight_halves u k).1, stripsBetween,
    Finset.sum_eq_zero fun c _ => if_pos Iff.rfl, add_zero]

/-- **Read backwards**: in the reversed stack, with the marks turned round, an unmarked
interval between two names has the colour less the total along one of them. -/
theorem intervalColour_reverse (hW : IsEvenAtCurves (layerSum w) names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) {w' : ℕ → ℕ → Bool → ZMod 2}
    {u' : ℕ → Bool} {k h : ℕ} {a a' : ι} {b : Bool} (hk : k < n)
    (hu' : ∀ j < n, u' j = reverseStack (names a) n j)
    (hh : min (stackHeight (names a) k) (stackHeight (names a') k) ≤ h ∧
      h ≤ max (stackHeight (names a) k) (stackHeight (names a') k))
    (hw : ∀ j h c, j < n → h ≤ 2 * T → w' (n - 1 - j) (2 * T - h) (!c) = w j h c)
    (hself : w k h b = 0) :
    pathParity (layerSum w) (names a) n + intervalColour w' T u' (n - 1 - k) (2 * T - h) (!b) =
      intervalColour w T (names a) k h b := by
  have hsumw : ∀ j h, j < n → h ≤ 2 * T →
      layerSum w' (n - 1 - j) (2 * T - h) = layerSum w j h := fun j h hj hh => by
    rw [layerSum, layerSum, ← hw j h true hj hh, ← hw j h false hj hh]
    exact add_comm _ _
  have hle : ∀ s i, i ≤ n → Nat.count (fun i => names s i = true) i ≤ T := fun s i hi =>
    hT s ▸ Nat.count_monotone _ hi
  have hheight : ∀ j, j < n → stackHeight u' (n - 1 - j) + stackHeight (names a) j = 2 * T :=
    fun j hj => by
      have h' := stackHeight_reverseStack (u := names a) (show n - 1 - j < n by omega)
      rw [hT a, show n - 1 - (n - 1 - j) = j by omega] at h'
      rwa [stackHeight_congr (v := reverseStack (names a) n) fun i hi => hu' i (by omega)]
  have h₁ := stackHeight_halves (names a) k
  have h₂ := stackHeight_halves (names a') k
  have hbound := hle a (k + 1) hk
  have hbound' := hle a' (k + 1) hk
  have hmono := Nat.count_monotone (fun i => names a i = true) (Nat.le_succ k)
  have hmono' := Nat.count_monotone (fun i => names a' i = true) (Nat.le_succ k)
  simp only [Nat.succ_eq_add_one] at hmono hmono'
  have h2T : h ≤ 2 * T := by omega
  -- the cell beyond the interval, read backwards
  have hcell : pathParity (layerSum w) (names a) n +
      gapParity (layerSum w') T u' (n - 1 - k) (T - (h + 1) / 2) =
        gapParity (layerSum w) T (names a) (k + 1) ((h + 1) / 2) := by
    have hpath : pathParity (layerSum w') u' (n - 1 - k) =
        ∑ j ∈ Finset.Ico (k + 1) n, layerSum w j (stackHeight (names a) j) := by
      rw [pathParity]
      refine Finset.sum_nbij' (fun i => n - 1 - i) (fun j => n - 1 - j) (fun i hi => ?_)
        (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) fun i hi => ?_
      all_goals simp only [Finset.mem_range, Finset.mem_Ico] at *
      any_goals omega
      have e := hheight (n - 1 - i) (by omega)
      have e' := hsumw (n - 1 - i) (stackHeight (names a) (n - 1 - i)) (by omega) (by omega)
      rw [show n - 1 - (n - 1 - i) = i by omega] at e e'
      rwa [show 2 * T - stackHeight (names a) (n - 1 - i) = stackHeight u' i by omega] at e'
    have hcount : Nat.count (fun i => u' i = true) (n - 1 - k) =
        T - Nat.count (fun i => names a i = true) (k + 1) := by
      rw [count_congr (v := reverseStack (names a) n) fun i hi => hu' i (by omega)]
      have h' := count_reverseStack (u := names a) (show n - 1 - k ≤ n by omega)
      rw [hT a, show n - (n - 1 - k) = k + 1 by omega] at h'
      omega
    have hstrip : stripsBetween (layerSum w') T (n - 1 - k)
        (T - Nat.count (fun i => names a i = true) (k + 1)) (T - (h + 1) / 2) =
        stripsBetween (layerSum w) T (k + 1) (Nat.count (fun i => names a i = true) (k + 1))
          ((h + 1) / 2) := by
      unfold stripsBetween
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_range] at hc
      by_cases hcc : T - 1 - c < Nat.count (fun i => names a i = true) (k + 1) ↔
          T - 1 - c < (h + 1) / 2
      · rw [if_pos hcc, if_pos (by omega)]
      rw [if_neg hcc, if_neg (by omega)]
      have hcr : Crosses (names a) (names a') (k + 1) (T - 1 - c) := by
        unfold Crosses
        omega
      have hk' : k + 1 < n := by
        refine lt_of_le_of_ne hk fun e => not_crosses_of_count_eq ?_ _ hcr
        rw [show k + 1 = n from e, hT a, hT a']
      have he := hW a a' k (T - 1 - c) hk' hcr
      have e₁ := hsumw (k + 1) (2 * (T - 1 - c) + 2) hk' (by omega)
      have e₂ := hsumw (k + 1) (2 * (T - 1 - c) + 1) hk' (by omega)
      rw [show n - 1 - (k + 1) = n - 1 - k - 1 by omega] at e₁ e₂
      rw [show 2 * T - (2 * (T - 1 - c) + 2) = 2 * c by omega] at e₁
      rw [show 2 * T - (2 * (T - 1 - c) + 1) = 2 * c + 1 by omega] at e₂
      rw [stripParity, stripParity, Nat.add_sub_cancel, e₁, e₂]
      rw [add_assoc] at he
      rw [CharTwo.add_eq_zero.1 he, add_comm]
    rw [gapParity, gapParity, hpath, hcount, hstrip, pathParity, pathParity,
      ← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ n by omega)]
    generalize ∑ j ∈ Finset.range (k + 1), layerSum w j (stackHeight (names a) j) = p
    generalize ∑ j ∈ Finset.Ico (k + 1) n, layerSum w j (stackHeight (names a) j) = q
    generalize stripsBetween (layerSum w) T (k + 1) _ _ = r
    revert p q r
    decide
  have hlohi : (∃ s, stackHeight (names s) k ≤ h) ∧ ∃ s, h ≤ stackHeight (names s) k := by
    refine ⟨?_, ?_⟩
    · rcases min_le_iff.1 hh.1 with e | e
      exacts [⟨a, e⟩, ⟨a', e⟩]
    · rcases le_max_iff.1 hh.2 with e | e
      exacts [⟨a, e⟩, ⟨a', e⟩]
  rw [gapParity_succ hW hT hk h2T hlohi.1 hlohi.2 a,
    show T - (h + 1) / 2 = (2 * T - h) / 2 by omega] at hcell
  have hfalse : w' (n - 1 - k) (2 * T - h) false = w k h true := hw k h true hk h2T
  rw [intervalColour, intervalColour, ← add_assoc, hcell, hfalse, layerSum]
  cases b <;> simp [hself, add_assoc, CharTwo.add_self_eq_zero]

end NormalSurfaces.Haken

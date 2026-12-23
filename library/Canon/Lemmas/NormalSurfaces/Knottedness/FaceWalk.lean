/-
The faces of disjoint chords in a polygon, walked along positions.
-/
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set

/-!
# Faces of non-crossing chords

Numbers below `L` are the gaps on the rim of a polygon, some of them begun by a point, and the
points are joined by chords that do not cross.  The walk round a face goes to the next gap, or
along the chord at the point in between.  Seen from its first gap a face is walked in increasing
order, and two faces do not interleave.  So a region cut along arcs keeps, on each of its parts,
the order of the rim of the whole.

## Main definitions

* `NormalSurfaces.ChordSystem`: the chords in positions, with `ChordSystem.step` the walk.

## Main results

* `NormalSurfaces.ChordSystem.lt_of_lt_return`: a face is walked in increasing order.
* `NormalSurfaces.ChordSystem.mem_interval_iff`: two faces do not interleave.
-/

namespace NormalSurfaces

/-- Chords that do not cross, between some of the positions from `1` to `L - 1`. -/
structure ChordSystem (L : ℕ) where
  /-- The positions of the points. -/
  isPoint : ℕ → Bool
  /-- The other end of the chord at a point. -/
  mate : ℕ → ℕ
  /-- Points lie inside. -/
  bounds : ∀ a, isPoint a = true → 0 < a ∧ a < L
  /-- Chords end at points. -/
  isPoint_mate : ∀ a, isPoint a = true → isPoint (mate a) = true
  /-- Chords have two ends. -/
  mate_mate : ∀ a, isPoint a = true → mate (mate a) = a
  /-- A chord does not return to its start. -/
  mate_ne : ∀ a, isPoint a = true → mate a ≠ a
  /-- Chords do not cross. -/
  noncrossing : ∀ a c, isPoint a = true → isPoint c = true → a < c → c < mate a →
    a < mate c ∧ mate c < mate a

namespace ChordSystem

variable {L : ℕ} (W : ChordSystem L)

/-- The next gap of a face. -/
def step (n : ℕ) : ℕ :=
  if W.isPoint (n + 1) then W.mate (n + 1) else if n + 1 < L then n + 1 else 0

/-- Gaps are walked to gaps. -/
theorem step_lt (n : ℕ) (hL : 0 < L) : W.step n < L := by
  unfold step
  split_ifs with h₁ h₂
  · exact (W.bounds _ (W.isPoint_mate _ h₁)).2
  · exact h₂
  · exact hL

/-- Gaps are walked to gaps, any number of times. -/
theorem iterate_step_lt {n : ℕ} (hn : n < L) (k : ℕ) : W.step^[k] n < L := by
  cases k with
  | zero => exact hn
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact W.step_lt _ (by omega)

/-- A chord has no point of another one on exactly one side. -/
theorem mem_chord_iff {s c : ℕ} (hs : W.isPoint s = true) (hc : W.isPoint c = true) :
    s < c ∧ c < W.mate s ↔ s < W.mate c ∧ W.mate c < W.mate s := by
  constructor
  · exact fun h => W.noncrossing s c hs hc h.1 h.2
  · intro h
    have := W.noncrossing s (W.mate c) hs (W.isPoint_mate c hc) h.1 h.2
    rwa [W.mate_mate c hc] at this

/-- A face lies on one side of each chord. -/
theorem step_mem_Ico_iff {s n : ℕ} (hs : W.isPoint s = true) (hlt : s < W.mate s) (hn : n < L) :
    s ≤ W.step n ∧ W.step n < W.mate s ↔ s ≤ n ∧ n < W.mate s := by
  have hb := W.bounds _ (W.isPoint_mate s hs)
  have hb' := W.bounds s hs
  unfold step
  split_ifs with h₁ h₂
  · rcases eq_or_ne (n + 1) s with e | e
    · rw [e]
      omega
    rcases eq_or_ne (n + 1) (W.mate s) with e' | e'
    · rw [e', W.mate_mate s hs]
      omega
    have hne₁ : W.mate (n + 1) ≠ s := fun e'' => e' (by rw [← e'', W.mate_mate _ h₁])
    have hne₂ : W.mate (n + 1) ≠ W.mate s := fun e'' =>
      e (by rw [← W.mate_mate _ h₁, e'', W.mate_mate s hs])
    have := W.mem_chord_iff hs h₁
    omega
  · have e₁ : n + 1 ≠ s := fun e => h₁ (e ▸ hs)
    have e₂ : n + 1 ≠ W.mate s := fun e => h₁ (e ▸ W.isPoint_mate s hs)
    omega
  · omega

/-- A face lies on one side of each chord, wherever it has got to. -/
theorem iterate_mem_Ico_iff {s n : ℕ} (hs : W.isPoint s = true) (hlt : s < W.mate s) (hn : n < L)
    (k : ℕ) : s ≤ W.step^[k] n ∧ W.step^[k] n < W.mate s ↔ s ≤ n ∧ n < W.mate s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', W.step_mem_Ico_iff hs hlt (W.iterate_step_lt hn k), ih]

/-- From a gap that no later gap of its face goes below, the walk increases until it comes back. -/
theorem step_gt_or_eq {m : ℕ} (hm : m < L) (hmin : ∀ k, m ≤ W.step^[k] m) (k : ℕ) :
    W.step^[k] m < W.step^[k + 1] m ∨ W.step^[k + 1] m = m := by
  set n := W.step^[k] m with hn'
  have hn : n < L := W.iterate_step_lt hm k
  have hmn : m ≤ n := hmin k
  have hnext : m ≤ W.step n := by
    have := hmin (k + 1)
    rwa [Function.iterate_succ_apply'] at this
  rw [Function.iterate_succ_apply', ← hn']
  unfold step at hnext ⊢
  split_ifs at hnext ⊢ with h₁ h₂
  · rcases lt_or_gt_of_ne (W.mate_ne _ h₁) with hlt | hgt
    · right
      have hs := W.isPoint_mate _ h₁
      have hms : W.mate (W.mate (n + 1)) = n + 1 := W.mate_mate _ h₁
      have hiff := W.iterate_mem_Ico_iff hs (by omega) hm k
      rw [hms, ← hn'] at hiff
      have := hiff.1 ⟨by omega, by omega⟩
      omega
    · left
      omega
  · exact Or.inl (Nat.lt_succ_self n)
  · exact Or.inr (by omega)

/-- Before coming back, the walk from the first gap of a face increases. -/
theorem lt_of_lt_return {m : ℕ} (hm : m < L) (hmin : ∀ k, m ≤ W.step^[k] m) {k l : ℕ} (hkl : k < l)
    (hfree : ∀ i, 0 < i → i ≤ l → W.step^[i] m ≠ m) : W.step^[k] m < W.step^[l] m := by
  induction l with
  | zero => omega
  | succ l ih =>
    have hstep := (W.step_gt_or_eq hm hmin l).resolve_right (hfree (l + 1) (by omega) le_rfl)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkl) with rfl | hlt
    · exact hstep
    · exact (ih hlt fun i hi hil => hfree i hi (by omega)).trans hstep

/-- Faces do not interleave: between two gaps of one face another face lies wholly or not at all,
when every gap comes back to itself. -/
theorem mem_interval_iff (hper : ∀ n < L, ∀ k, ∃ j, W.step^[j] (W.step^[k] n) = n) {a b c d : ℕ}
    (ha : a < L) (hb : b < L) (hac : a < c) (hc : ∃ k, W.step^[k] a = c)
    (hd : ∃ k, W.step^[k] b = d) (hne : ∀ k, W.step^[k] a ≠ b) :
    a < b ∧ b < c ↔ a < d ∧ d < c := by
  classical
  have key : ∀ x y, x < L → (∀ k, W.step^[k] a ≠ x) → (∃ k, W.step^[k] x = y) →
      a < x → x < c → a < y ∧ y < c := by
    rintro x y hx hxa ⟨k, rfl⟩ hax hxc
    -- the first gap of the face of `a`
    have hex : ∃ n, ∃ i, W.step^[i] a = n := ⟨a, 0, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
    set m := Nat.find hex with hm'
    have hm : m < L := hi₀ ▸ W.iterate_step_lt ha i₀
    have hmin : ∀ i, m ≤ W.step^[i] m := fun i =>
      Nat.find_min' hex ⟨i + i₀, by rw [Function.iterate_add_apply, hi₀]⟩
    have ha' : ∃ i, W.step^[i] m = a := by
      obtain ⟨j, hj⟩ := hper a ha i₀
      exact ⟨j, by rw [← hi₀, hj]⟩
    obtain ⟨kc, hkc⟩ := hc
    have hc' : ∃ i, W.step^[i] m = c := by
      obtain ⟨i, hi⟩ := ha'
      exact ⟨kc + i, by rw [Function.iterate_add_apply, hi, hkc]⟩
    have hia := Nat.find_spec ha'
    have hic := Nat.find_spec hc'
    set ia := Nat.find ha' with hia'
    set ic := Nat.find hc' with hic'
    -- no return before either
    have hfree : ∀ {z : ℕ} (hz : ∃ i, W.step^[i] m = z) (i : ℕ), 0 < i → i ≤ Nat.find hz →
        W.step^[i] m ≠ m := by
      intro z hz i hi hile e
      refine Nat.find_min hz (show Nat.find hz - i < Nat.find hz by omega) ?_
      conv_rhs => rw [← Nat.find_spec hz, ← Nat.sub_add_cancel hile, Function.iterate_add_apply, e]
    have hiac : ia < ic := by
      rcases lt_trichotomy ia ic with h | h | h
      · exact h
      · rw [h, hic] at hia
        omega
      · have := W.lt_of_lt_return hm hmin h (hfree ha')
        rw [hia, hic] at this
        omega
    -- the step over `x`
    have hover : ∃ i, ia ≤ i ∧ i < ic ∧ W.step^[i] m < x ∧ x < W.step^[i + 1] m := by
      by_contra hcon
      push Not at hcon
      have : ∀ i, ia ≤ i → i ≤ ic → W.step^[i] m < x := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => intro _; omega
        | succ i hi ih =>
          intro hile
          have h1 := hcon i hi (by omega) (ih (by omega))
          refine h1.lt_of_ne fun e => hxa (i + 1 - ia) ?_
          rw [← hia, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), e]
      have := this ic hiac.le le_rfl
      omega
    obtain ⟨i, hi, hi', hlo, hhi⟩ := hover
    have hu : a ≤ W.step^[i] m := by
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hia]
      · have := W.lt_of_lt_return hm hmin h fun j hj hjl => hfree hc' j hj (by omega)
        omega
    have hv : W.step^[i + 1] m ≤ c := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi') with h | h
      · rw [show i + 1 = ic from h, hic]
      · have := W.lt_of_lt_return hm hmin h (hfree hc')
        simp only [Nat.succ_eq_add_one] at this
        omega
    -- the step runs along a chord
    rw [Function.iterate_succ_apply'] at hhi hv
    set u := W.step^[i] m
    by_cases hp : W.isPoint (u + 1) = true
    · have hst : W.step u = W.mate (u + 1) := if_pos hp
      have := (W.iterate_mem_Ico_iff hp (by omega) hx k).2 ⟨by omega, by omega⟩
      omega
    · exfalso
      simp only [step, hp, Bool.false_eq_true, if_false] at hhi
      split_ifs at hhi <;> omega
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := hper b hb k
  refine ⟨fun h => key b d hb hne ⟨k, hk⟩ h.1 h.2, fun h => key d b ?_ ?_ ⟨j, ?_⟩ h.1 h.2⟩
  · exact hk ▸ W.iterate_step_lt hb k
  · intro i hi
    exact hne (j + i) (by rw [Function.iterate_add_apply, hi, ← hk, hj])
  · rw [← hk, hj]

end ChordSystem

end NormalSurfaces

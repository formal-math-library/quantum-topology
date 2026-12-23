import Canon.Models.TangleStacking.CircleLift
import Mathlib.Topology.Order.IntermediateValue

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

variable (f : I → ℝ)

open Classical in
/-- The cut point of the level `c`: `0` at or below `f 0`, `1` above `f 1`, and in between a point
where `f` takes the value `c`. -/
def cutPoint (hf : Continuous f) (c : ℝ) : I :=
  if h0 : c ≤ f 0 then 0 else if h1 : f 1 < c then 1 else
    (Set.mem_range.1 (intermediate_value_univ 0 1 hf ⟨(not_le.1 h0).le, not_lt.1 h1⟩)).choose

variable {f}

/-- The three cases of the cut point. -/
theorem cutPoint_spec (hf : Continuous f) (c : ℝ) :
    (c ≤ f 0 → cutPoint f hf c = 0) ∧ (¬ c ≤ f 0 → f 1 < c → cutPoint f hf c = 1) ∧
      (f 0 < c → c ≤ f 1 → f (cutPoint f hf c) = c) := by
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · unfold cutPoint
    rw [dif_pos h0]
  · unfold cutPoint
    rw [dif_neg h0, dif_pos h1]
  · unfold cutPoint
    rw [dif_neg (not_le.2 h0), dif_neg (not_lt.2 h1)]
    exact (Set.mem_range.1 (intermediate_value_univ 0 1 hf ⟨h0.le, h1⟩)).choose_spec

/-- Below `f 1`, the level is at most the value at its cut point. -/
theorem le_cutPoint (hf : Continuous f) {c : ℝ} (hc : c ≤ f 1) : c ≤ f (cutPoint f hf c) := by
  by_cases h0 : c ≤ f 0
  · rw [(cutPoint_spec hf c).1 h0]
    exact h0
  · rw [(cutPoint_spec hf c).2.2 (not_le.1 h0) hc]

/-- Above `f 0`, the value at the cut point is at most the level. -/
theorem cutPoint_le (hf : Continuous f) {c : ℝ} (hc : f 0 ≤ c) : f (cutPoint f hf c) ≤ c := by
  by_cases h0 : c ≤ f 0
  · rw [(cutPoint_spec hf c).1 h0]
    exact hc
  · by_cases h1 : f 1 < c
    · rw [(cutPoint_spec hf c).2.1 h0 h1]
      exact h1.le
    · rw [(cutPoint_spec hf c).2.2 (not_le.1 h0) (not_lt.1 h1)]

/-- For monotone `f`, the cut point is monotone in the level. -/
theorem cutPoint_mono (hf : Continuous f) (hm : Monotone f) {c c' : ℝ} (hcc : c ≤ c') :
    cutPoint f hf c ≤ cutPoint f hf c' := by
  by_contra hlt
  push Not at hlt
  by_cases h0 : c ≤ f 0
  · rw [(cutPoint_spec hf c).1 h0] at hlt
    exact absurd (unitInterval.nonneg (cutPoint f hf c')) (not_le.2 hlt)
  · by_cases h1 : f 1 < c'
    · rw [(cutPoint_spec hf c').2.1 (fun h => h0 (hcc.trans h)) h1] at hlt
      exact absurd (unitInterval.le_one (cutPoint f hf c)) (not_le.2 hlt)
    · have e1 := (cutPoint_spec hf c).2.2 (not_le.1 h0) (hcc.trans (not_lt.1 h1))
      have e2 := (cutPoint_spec hf c').2.2 (lt_of_lt_of_le (not_le.1 h0) hcc) (not_lt.1 h1)
      have := hm hlt.le
      rw [e1, e2] at this
      have hceq : c = c' := le_antisymm hcc this
      subst hceq
      exact lt_irrefl _ hlt

/-- A continuous monotone `f` on `I` is cut into pieces on each of which it stays between two
consecutive integers. -/
theorem exists_cuts (hf : Continuous f) (hm : Monotone f) :
    ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧ u 0 = 0 ∧ u (Fin.last _) = 1 ∧
      ∀ i : Fin (n + 1), ∃ m : ℤ, ∀ v : I, u i.castSucc ≤ v → v ≤ u i.succ →
        (m : ℝ) ≤ f v ∧ f v ≤ m + 1 := by
  have h01 : f 0 ≤ f 1 := hm (unitInterval.le_one 0)
  have hfl : ⌊f 0⌋ ≤ ⌊f 1⌋ := Int.floor_mono h01
  have hn : (((⌊f 1⌋ - ⌊f 0⌋).toNat : ℕ) : ℤ) = ⌊f 1⌋ - ⌊f 0⌋ := Int.toNat_of_nonneg (by omega)
  have hnR : (((⌊f 1⌋ - ⌊f 0⌋).toNat : ℕ) : ℝ) = (⌊f 1⌋ : ℝ) - ⌊f 0⌋ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hn
    push_cast at this
    exact this
  have hf0 := Int.floor_le (f 0)
  have hf0' := Int.lt_floor_add_one (f 0)
  have hf1 := Int.floor_le (f 1)
  have hf1' := Int.lt_floor_add_one (f 1)
  refine ⟨(⌊f 1⌋ - ⌊f 0⌋).toNat, fun k => cutPoint f hf ((⌊f 0⌋ : ℝ) + ((k : ℕ) : ℝ)),
    fun a b hab => cutPoint_mono hf hm ?_, ?_, ?_, fun i => ⟨⌊f 0⌋ + (i : ℕ), fun v hv1 hv2 => ?_⟩⟩
  · have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
    linarith
  · exact (cutPoint_spec hf _).1 (by simp only [Fin.val_zero, Nat.cast_zero, add_zero]; exact hf0)
  · simp only [Fin.val_last]
    push_cast
    rw [hnR]
    refine (cutPoint_spec hf _).2.1 ?_ ?_
    · push Not
      linarith
    · linarith
  · have hi : ((i : ℕ) : ℝ) ≤ (((⌊f 1⌋ - ⌊f 0⌋).toNat : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 i.2
    rw [hnR] at hi
    push_cast
    constructor
    · calc (⌊f 0⌋ : ℝ) + (i : ℕ) ≤ f (cutPoint f hf ((⌊f 0⌋ : ℝ) + ((i.castSucc : ℕ) : ℝ))) :=
            le_cutPoint hf (by
              have : ((i.castSucc : ℕ) : ℝ) = (i : ℕ) := by simp
              linarith)
        _ ≤ f v := hm hv1
    · calc f v ≤ f (cutPoint f hf ((⌊f 0⌋ : ℝ) + ((i.succ : ℕ) : ℝ))) := hm hv2
        _ ≤ (⌊f 0⌋ : ℝ) + ((i.succ : ℕ) : ℝ) := cutPoint_le hf (by
            have : (0 : ℝ) ≤ ((i.succ : ℕ) : ℝ) := Nat.cast_nonneg _
            simp only [Fin.val_succ] at this ⊢
            push_cast
            linarith)
        _ = (⌊f 0⌋ : ℝ) + (i : ℕ) + 1 := by simp only [Fin.val_succ]; push_cast; ring

/-- The point of the piece `[a, b]` of `I` at the parameter `v`. -/
theorem projIcc_mem_piece {a b : I} (hab : a ≤ b) (v : I) :
    a ≤ projIcc (0 : ℝ) 1 zero_le_one ((1 - v) * a + v * b) ∧
      projIcc (0 : ℝ) 1 zero_le_one ((1 - v) * a + v * b) ≤ b := by
  have ha0 := a.2.1
  have hb1 := b.2.2
  have hv0 := v.2.1
  have hv1 := v.2.2
  have hab' : (a : ℝ) ≤ b := hab
  have h1 : (a : ℝ) ≤ (1 - v) * a + v * b := by nlinarith
  have h2 : (1 - (v : ℝ)) * a + v * b ≤ b := by nlinarith
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  exact ⟨h1, h2⟩

end TangleStacking

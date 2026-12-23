/-
The height over a set as a function on the whole space.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic

/-!
# The height over a set

An open part of a space comes with a height that tends to `-∞` at a set `X` and is less than `c`.
The exponential of the height extends to the space, by zero on `X` and by `exp c` elsewhere.

## Main definition and result

* `Supplements.RegularNeighbourhood.level`: the function.
* `Supplements.RegularNeighbourhood.continuous_level`: it is continuous.
-/

open Set Filter Topology Function

noncomputable section

namespace Supplements.RegularNeighbourhood

variable {M Y : Type*} {X : Set M} {Φ : Y → M} {t : Y → ℝ} {b c : ℝ}

open Classical in
/-- The function on a space which is zero on `X` and `exp (t y)` at the point `Φ y`, and which has
the value `exp c` elsewhere. -/
def level (X : Set M) (Φ : Y → M) (t : Y → ℝ) (c : ℝ) : M → ℝ :=
  extend Φ (fun y => Real.exp (t y)) fun x => if x ∈ X then 0 else Real.exp c

theorem level_apply (hΦ : Injective Φ) (y : Y) : level X Φ t c (Φ y) = Real.exp (t y) :=
  hΦ.extend_apply _ _ y

theorem level_le_exp_iff (hΦ : Injective Φ) (hX : ∀ y, Φ y ∉ X) (hb : b < c) (x : M) :
    level X Φ t c x ≤ Real.exp b ↔ x ∈ X ∪ Φ '' {y | t y ≤ b} := by
  classical
  by_cases hx : ∃ y, Φ y = x
  · obtain ⟨y, rfl⟩ := hx
    simp [level_apply hΦ, hX y, hΦ.mem_set_image]
  · have h1 : x ∉ Φ '' {y | t y ≤ b} := fun h => hx (h.imp fun _ h => h.2)
    rw [level, extend_apply' _ _ _ hx]
    by_cases hxX : x ∈ X
    · simp [hxX, (Real.exp_pos b).le]
    · simp [hxX, h1, hb]

theorem level_lt_exp_iff (hΦ : Injective Φ) (hX : ∀ y, Φ y ∉ X) (hb : b ≤ c) (x : M) :
    level X Φ t c x < Real.exp b ↔ x ∈ X ∪ Φ '' {y | t y < b} := by
  classical
  by_cases hx : ∃ y, Φ y = x
  · obtain ⟨y, rfl⟩ := hx
    simp [level_apply hΦ, hX y, hΦ.mem_set_image]
  · have h1 : x ∉ Φ '' {y | t y < b} := fun h => hx (h.imp fun _ h => h.2)
    rw [level, extend_apply' _ _ _ hx]
    by_cases hxX : x ∈ X
    · simp [hxX, Real.exp_pos b]
    · simp [hxX, h1, hb]

/-- The function is zero on `X` alone and lies between zero and `exp c`. -/
theorem level_spec (hΦ : Injective Φ) (hX : ∀ y, Φ y ∉ X) (ht : ∀ y, t y < c) (x : M) :
    (level X Φ t c x = 0 ↔ x ∈ X) ∧ 0 ≤ level X Φ t c x ∧ level X Φ t c x ≤ Real.exp c := by
  classical
  by_cases hx : ∃ y, Φ y = x
  · obtain ⟨y, rfl⟩ := hx
    simp [level_apply hΦ, hX y, Real.exp_nonneg, (ht y).le]
  · rw [level, extend_apply' _ _ _ hx]
    by_cases hxX : x ∈ X
    · simp [hxX, Real.exp_nonneg]
    · simp [hxX, Real.exp_nonneg]

variable [TopologicalSpace M] [T2Space M]

/-- The function is continuous when the points up to each height below `c` form a compact set with
`X`, and those below each height an open one. -/
theorem continuous_level (hΦ : Injective Φ) (hX : ∀ y, Φ y ∉ X) (ht : ∀ y, t y < c)
    (hc : ∀ b < c, IsCompact (X ∪ Φ '' {y | t y ≤ b}))
    (ho : ∀ b ≤ c, IsOpen (X ∪ Φ '' {y | t y < b})) : Continuous (level X Φ t c) := by
  have h1 : ∀ b < c, IsOpen {x | Real.exp b < level X Φ t c x} := fun b hb => by
    have : {x | Real.exp b < level X Φ t c x} = (X ∪ Φ '' {y | t y ≤ b})ᶜ := by
      ext x
      rw [mem_compl_iff, ← level_le_exp_iff hΦ hX hb, not_le, mem_ofPred_eq]
    exact this ▸ (hc b hb).isClosed.isOpen_compl
  have hspec := level_spec hΦ hX ht
  refine OrderTopology.continuous_iff.2 fun a => ⟨?_, ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · convert isOpen_univ
      exact eq_univ_of_forall fun x => ha.trans_le (hspec x).2.1
    · have : level X Φ t c ⁻¹' Ioi 0 = ⋃ b ∈ Iio c, {x | Real.exp b < level X Φ t c x} := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Iio, mem_ofPred_eq, exists_prop]
        refine ⟨fun hx => ?_, fun ⟨b, _, hb⟩ => (Real.exp_pos b).trans hb⟩
        refine ⟨Real.log (level X Φ t c x) - 1, ?_, ?_⟩
        · have := (Real.log_le_iff_le_exp hx).2 (hspec x).2.2
          linarith
        · rw [← Real.lt_log_iff_exp_lt hx]
          linarith
      exact this ▸ isOpen_biUnion fun b hb => h1 b hb
    · rcases lt_or_ge a (Real.exp c) with hac | hac
      · have := h1 (Real.log a) ((Real.log_lt_iff_lt_exp ha).2 hac)
        rwa [Real.exp_log ha] at this
      · convert isOpen_empty
        exact eq_empty_of_forall_notMem fun x hx => not_lt.2 ((hspec x).2.2.trans hac) hx
  · rcases le_or_gt a 0 with ha | ha
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun x hx => not_lt.2 (ha.trans (hspec x).2.1) hx
    · rcases le_or_gt a (Real.exp c) with hac | hac
      · convert ho (Real.log a) ((Real.log_le_iff_le_exp ha).2 hac)
        ext x
        rw [← level_lt_exp_iff hΦ hX ((Real.log_le_iff_le_exp ha).2 hac), Real.exp_log ha]
        rfl
      · convert isOpen_univ
        exact eq_univ_of_forall fun x => (hspec x).2.2.trans_lt hac

end Supplements.RegularNeighbourhood

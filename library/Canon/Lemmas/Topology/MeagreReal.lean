/-
Meagre sets of real numbers.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Meagre sets of real numbers

Countable sets of real numbers are meagre, and no interval is.  An interval stays so if a closed set
of smaller measure is removed.
-/

open Set MeasureTheory

/-- **A countable set of real numbers is meagre.** -/
theorem Set.Countable.isMeagre {T : Set ℝ} (hT : T.Countable) : IsMeagre T := by
  rw [← biUnion_of_singleton T]
  exact isMeagre_biUnion hT fun t _ => (isClosed_singleton.isNowhereDense_iff.2
    (interior_singleton t)).isMeagre

theorem Set.Finite.isMeagre {T : Set ℝ} (hT : T.Finite) : IsMeagre T := hT.countable.isMeagre

theorem Real.not_isMeagre_Ioo {a b : ℝ} (h : a < b) : ¬IsMeagre (Ioo a b) :=
  not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.2 h)

/-- **Every interval has a point outside a given meagre set.** -/
theorem IsMeagre.exists_mem_Ioo {T : Set ℝ} (hT : IsMeagre T) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Ioo a b, t ∉ T :=
  not_subset.1 fun h' => Real.not_isMeagre_Ioo h (hT.mono h')

/-- **An interval without a closed set of smaller measure is not meagre.** -/
theorem IsClosed.not_isMeagre_Ioo_sdiff {C : Set ℝ} (hC : IsClosed C) {a b : ℝ}
    (h : volume C < volume (Ioo a b)) : ¬IsMeagre (Ioo a b \ C) :=
  not_isMeagre_of_isOpen (isOpen_Ioo.sdiff hC)
    (nonempty_iff_ne_empty.2 fun h' => (measure_mono (sdiff_eq_bot_iff.1 h')).not_gt h)

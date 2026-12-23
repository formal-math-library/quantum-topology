import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Compact sets that consist of intervals

A compact subset of a line that is an interval near each of its points is the union of finitely many
closed intervals that do not meet and have more than one point.

## Main definitions

* `FiniteIntervals.IsStart`, `FiniteIntervals.IsStop`: an interval of a set begins or ends at a
  point.
* `FiniteIntervals.IsLocallyInterval`: the sets that are intervals near each of their points.

## Main results

* `FiniteIntervals.IsLocallyInterval.finite`: there are finitely many intervals.
* `FiniteIntervals.IsLocallyInterval.exists_bijOn`: the intervals of a compact set.
-/

open Set Filter Topology

namespace FiniteIntervals

section Ends

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] {O : Set α} {a b t : α}

/-- An interval of the set `O` begins at `t`. -/
def IsStart (O : Set α) (t : α) : Prop := ∀ᶠ u in 𝓝 t, u ∈ O ↔ t ≤ u

/-- An interval of the set `O` ends at `t`. -/
def IsStop (O : Set α) (t : α) : Prop := ∀ᶠ u in 𝓝 t, u ∈ O ↔ u ≤ t

/-- The set `O` is an interval with more than one point near each of its points. -/
def IsLocallyInterval (O : Set α) : Prop := ∀ t ∈ O, O ∈ 𝓝 t ∨ IsStart O t ∨ IsStop O t

theorem IsStart.mem (h : IsStart O t) : t ∈ O := h.self_of_nhds.2 le_rfl

theorem IsStop.mem (h : IsStop O t) : t ∈ O := h.self_of_nhds.2 le_rfl

variable [OrderTopology α] [DenselyOrdered α]

theorem IsStart.notMem_nhds [NoMinOrder α] (h : IsStart O t) : O ∉ 𝓝 t := fun h' => by
  obtain ⟨u, hu, hut⟩ := (((h.and h').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := t) (s := Iio t))).exists
  exact (hu.1.1 hu.2).not_gt hut

theorem IsStop.notMem_nhds [NoMaxOrder α] (h : IsStop O t) : O ∉ 𝓝 t :=
  IsStart.notMem_nhds (α := αᵒᵈ) (O := OrderDual.ofDual ⁻¹' O) h

theorem IsStart.not_isStop [NoMaxOrder α] (h : IsStart O t) : ¬IsStop O t := fun h' => by
  obtain ⟨u, hu, hut⟩ := (((h.and h').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := t) (s := Ioi t))).exists
  exact (hu.2.1 (hu.1.2 (le_of_lt hut))).not_gt hut

/-- An interval in the set `O` does not go on beyond the beginning of an interval of `O`. -/
theorem IsStart.le [NoMinOrder α] (h : IsStart O t) (hO : Icc a b ⊆ O) (htb : t ≤ b) : t ≤ a := by
  by_contra! hlt
  obtain ⟨u, hu, hu'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hlt)).exists
  exact hu'.2.not_ge (hu.1 (hO ⟨hu'.1.le, hu'.2.le.trans htb⟩))

/-- An interval in the set `O` does not go on beyond the end of an interval of `O`. -/
theorem IsStop.ge [NoMaxOrder α] (h : IsStop O t) (hO : Icc a b ⊆ O) (hta : a ≤ t) : b ≤ t :=
  IsStart.le (α := αᵒᵈ) (O := OrderDual.ofDual ⁻¹' O) h (fun _ hu => hO hu.symm) hta

end Ends

namespace IsLocallyInterval

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] {O : Set α} {t : α} (h : IsLocallyInterval O) (hO : IsCompact O)
include h hO

/-- The end of the interval of a point. -/
theorem exists_isStop [NoMaxOrder α] (ht : t ∈ O) : ∃ b, IsStop O b ∧ t ≤ b ∧ Icc t b ⊆ O := by
  obtain ⟨b, hb⟩ : ∃ b, IsLUB {u | t ≤ u ∧ Icc t u ⊆ O} b :=
    ⟨_, isLUB_csSup ⟨t, le_rfl, by simpa using ht⟩
      (hO.bddAbove.mono fun u hu => hu.2 ⟨hu.1, le_rfl⟩)⟩
  have htb : t ≤ b := hb.1 ⟨le_rfl, by simpa using ht⟩
  have h1 : Ico t b ⊆ O := fun u hu => by
    obtain ⟨v, hv, huv, -⟩ := hb.exists_between hu.2
    exact hv.2 ⟨hu.1, huv.le⟩
  have h2 : Icc t b ⊆ O := by
    obtain rfl | hlt := htb.eq_or_lt
    · simpa using ht
    · exact closure_Ico hlt.ne ▸ closure_minimal h1 hO.isClosed
  have h3 : O ∉ 𝓝[≥] b := fun h3 => by
    obtain ⟨c, hc, h4⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h3
    exact (hb.1 ⟨htb.trans (le_of_lt hc), fun u hu => (le_total u b).elim (fun h => h2 ⟨hu.1, h⟩)
      fun h => h4 ⟨h, hu.2⟩⟩).not_gt hc
  refine ⟨b, ((h b (h2 ⟨htb, le_rfl⟩)).resolve_left fun h4 => h3 (mem_nhdsWithin_of_mem_nhds h4)
    ).resolve_left fun h4 => h3 ?_, htb, h2⟩
  filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u h5 h6
  exact h5.2 h6

/-- The beginning of the interval of a point. -/
theorem exists_isStart [NoMinOrder α] (ht : t ∈ O) : ∃ a, IsStart O a ∧ a ≤ t ∧ Icc a t ⊆ O := by
  obtain ⟨a, h1, h2, h3⟩ := exists_isStop (α := αᵒᵈ) (O := OrderDual.ofDual ⁻¹' O)
    (fun t ht => (h t ht).imp_right Or.symm) hO ht
  exact ⟨a, h1, h2, fun _ hu => h3 hu.symm⟩

variable [NoMinOrder α]

/-- **A compact set has only finitely many intervals.** -/
theorem finite : {a | IsStart O a}.Finite := by
  have h1 : ∀ t ∈ O, ∀ᶠ u in 𝓝 t, IsStart O u → u = t := fun t ht => by
    obtain h1 | h1 | h1 := h t ht
    · filter_upwards [eventually_mem_nhds_iff.2 h1] with u hu h2 using absurd hu h2.notMem_nhds
    · filter_upwards [eventually_eventually_nhds.2 h1] with u hu h2
      refine le_antisymm (not_lt.1 fun h3 => h2.notMem_nhds ?_) (hu.self_of_nhds.1 h2.mem)
      filter_upwards [hu, lt_mem_nhds h3] with v hv h4 using hv.2 h4.le
    · filter_upwards [eventually_eventually_nhds.2 h1] with u hu h2
      refine le_antisymm (hu.self_of_nhds.1 h2.mem) (not_lt.1 fun h3 => h2.notMem_nhds ?_)
      filter_upwards [hu, gt_mem_nhds h3] with v hv h4 using hv.2 h4.le
  have h2 : (O ∩ {a | IsStart O a}).Finite := by
    refine hO.induction_on (p := fun s => (s ∩ {a | IsStart O a}).Finite) (by simp)
      (fun s s' hs h => h.subset (inter_subset_inter_left _ hs))
      (fun s s' h h' => by rw [union_inter_distrib_right]; exact h.union h') fun t ht =>
        ⟨_, mem_nhdsWithin_of_mem_nhds (h1 t ht), (finite_singleton t).subset fun u hu => hu.1 hu.2⟩
  exact h2.subset fun a ha => ⟨ha.mem, ha⟩

/-- **A compact set is the union of its intervals.** The function `b` gives their ends. -/
theorem exists_bijOn [NoMaxOrder α] :
    ∃ b : α → α, BijOn b {a | IsStart O a} {b | IsStop O b} ∧
      (∀ a, IsStart O a → a < b a ∧ Icc a (b a) ⊆ O) ∧
        ∀ t ∈ O, ∃ a, IsStart O a ∧ t ∈ Icc a (b a) := by
  choose! b hb hab hbO using fun a (ha : IsStart O a) => h.exists_isStop hO ha.mem
  refine ⟨b, ⟨hb, fun a ha a' ha' haa => ?_, fun c hc => ?_⟩, fun a ha =>
    ⟨(hab a ha).lt_of_ne fun h1 => ha.not_isStop (h1 ▸ hb a ha), hbO a ha⟩, fun t ht => ?_⟩
  · exact le_antisymm (ha.le (hbO a' ha') (haa ▸ hab a ha)) (ha'.le (hbO a ha) (haa ▸ hab a' ha'))
  · obtain ⟨a, ha, hac, haO⟩ := h.exists_isStart hO hc.mem
    exact ⟨a, ha, le_antisymm (hc.ge (hbO a ha) hac) ((hb a ha).ge haO (hab a ha))⟩
  · obtain ⟨a, ha, hat, haO⟩ := h.exists_isStart hO ht
    exact ⟨a, ha, hat, (hb a ha).ge haO (hab a ha)⟩

end IsLocallyInterval

end FiniteIntervals

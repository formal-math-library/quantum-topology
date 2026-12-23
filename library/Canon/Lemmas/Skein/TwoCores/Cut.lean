/-
Cutting the unit interval along two disjoint closed sets of times.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Cutting an interval of times along two disjoint closed sets

Let `A₁` and `A₂` be disjoint closed sets of times.  A property of the times of `[0, 1]` outside
`A₁ ∪ A₂` which passes from one such time to another whenever the interval between them misses
`A₁` or misses `A₂`, and which holds at the time `0`, holds at the time `1`.

In other words the times `0` and `1` are joined by a finite chain of times outside `A₁ ∪ A₂` in
which consecutive times span an interval disjoint from one of the two sets; the statement is
given as an induction principle so that no partition has to be named.  It is used for an isotopy
of framed links which meets two disjoint circles at disjoint sets of times: the isotopy is cut
into pieces each of which misses one of the circles.

## Main result

* `Skein.induction_Icc_of_disjoint_isClosed`: the induction principle.
-/

open Set
open scoped Topology

namespace Skein

/-- The times which can be reached: those spanning, with a time outside `A₁ ∪ A₂` at which the
property holds, an interval disjoint from `A₁` or from `A₂`. -/
private def cutReach (A₁ A₂ : Set ℝ) (P : ℝ → Prop) : Set ℝ :=
  {t | ∃ t' ∈ Icc (0 : ℝ) 1, t' ∉ A₁ ∪ A₂ ∧ P t' ∧
    (Disjoint (uIcc t' t) A₁ ∨ Disjoint (uIcc t' t) A₂)}

/-- The times which can be reached do not depend on the order of the two sets `A₁` and `A₂`. -/
private theorem cutReach_comm (A₁ A₂ : Set ℝ) (P : ℝ → Prop) :
    cutReach A₁ A₂ P = cutReach A₂ A₁ P := by
  ext t
  simp only [cutReach, mem_ofPred_eq, union_comm A₁ A₂, or_comm]

/-- A limit, in a point of `A₁`, of times which can be reached can be reached. -/
private theorem mem_cutReach_of_mem_closure_left {A₁ A₂ : Set ℝ} (h₂ : IsClosed A₂)
    (hd : Disjoint A₁ A₂) {P : ℝ → Prop}
    (hstep : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ∉ A₁ ∪ A₂ → b ∉ A₁ ∪ A₂ →
      (Disjoint (uIcc a b) A₁ ∨ Disjoint (uIcc a b) A₂) → P a → P b)
    {t : ℝ} (ht : t ∈ closure (cutReach A₁ A₂ P ∩ Icc (0 : ℝ) 1)) (ht₁ : t ∈ A₁) :
    t ∈ cutReach A₁ A₂ P := by
  have ht₂ : t ∉ A₂ := fun h => disjoint_left.1 hd ht₁ h
  obtain ⟨l, u, htlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h₂.isOpen_compl.mem_nhds ht₂)
  obtain ⟨x, hxlu, ⟨t', ht', ht'A, hPt', hdis⟩, hxI⟩ :=
    mem_closure_iff_nhds.1 ht _ (Ioo_mem_nhds htlu.1 htlu.2)
  have hxt : Disjoint (uIcc x t) A₂ :=
    disjoint_left.2 fun y hy hyA =>
      hlu (ordConnected_Ioo.uIcc_subset hxlu htlu hy) hyA
  rcases hdis with hdis | hdis
  · -- `x` is outside both sets, so the property holds at `x`
    have hxA : x ∉ A₁ ∪ A₂ := by
      rintro (h | h)
      · exact disjoint_left.1 hdis right_mem_uIcc h
      · exact hlu hxlu h
    exact ⟨x, hxI, hxA, hstep t' ht' x hxI ht'A hxA (Or.inl hdis) hPt', Or.inr hxt⟩
  · refine ⟨t', ht', ht'A, hPt', Or.inr ?_⟩
    exact (hdis.union_left hxt).mono_left uIcc_subset_uIcc_union_uIcc

/-- From a time of `A₁` which can be reached, later times can be reached. -/
private theorem exists_mem_cutReach_of_mem_left {A₁ A₂ : Set ℝ} (h₂ : IsClosed A₂)
    (hd : Disjoint A₁ A₂) {P : ℝ → Prop} {x : ℝ} (hx : x ∈ cutReach A₁ A₂ P) (hx₁ : x ∈ A₁)
    {y : ℝ} (hy : x < y) : (cutReach A₁ A₂ P ∩ Ioc x y).Nonempty := by
  have hx₂ : x ∉ A₂ := fun h => disjoint_left.1 hd hx₁ h
  obtain ⟨l, u, hxlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h₂.isOpen_compl.mem_nhds hx₂)
  obtain ⟨t', ht', ht'A, hPt', hdis⟩ := hx
  have hdis₂ : Disjoint (uIcc t' x) A₂ := by
    rcases hdis with hdis | hdis
    · exact absurd hx₁ (disjoint_left.1 hdis right_mem_uIcc)
    · exact hdis
  obtain ⟨z, hxz, hzy, hzu⟩ : ∃ z, x < z ∧ z ≤ y ∧ z < u :=
    ⟨min y ((x + u) / 2), lt_min hy (by linarith [hxlu.2]), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hxlu.2])⟩
  have hxz' : Disjoint (uIcc x z) A₂ :=
    disjoint_left.2 fun w hw hwA =>
      hlu (ordConnected_Ioo.uIcc_subset hxlu ⟨hxlu.1.trans hxz, hzu⟩ hw) hwA
  exact ⟨z, ⟨t', ht', ht'A, hPt',
    Or.inr ((hdis₂.union_left hxz').mono_left uIcc_subset_uIcc_union_uIcc)⟩, hxz, hzy⟩

/-- **Cutting along two disjoint closed sets of times.**  Let `A₁`, `A₂` be disjoint closed
subsets of the line and `P` a property of times.  Suppose that `P` passes from a time `a` to a
time `b` whenever both lie in `[0, 1]` outside `A₁ ∪ A₂` and the interval between them is
disjoint from `A₁` or from `A₂`.  If `P` holds at `0`, and `0` and `1` lie outside `A₁ ∪ A₂`, then
`P` holds at `1`. -/
theorem induction_Icc_of_disjoint_isClosed {A₁ A₂ : Set ℝ} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂)
    (hd : Disjoint A₁ A₂) {P : ℝ → Prop}
    (hstep : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ∉ A₁ ∪ A₂ → b ∉ A₁ ∪ A₂ →
      (Disjoint (uIcc a b) A₁ ∨ Disjoint (uIcc a b) A₂) → P a → P b)
    (h0 : (0 : ℝ) ∉ A₁ ∪ A₂) (h1 : (1 : ℝ) ∉ A₁ ∪ A₂) (hP : P 0) : P 1 := by
  have hstep' : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ∉ A₂ ∪ A₁ → b ∉ A₂ ∪ A₁ →
      (Disjoint (uIcc a b) A₂ ∨ Disjoint (uIcc a b) A₁) → P a → P b :=
    fun a ha b hb haA hbA hdis =>
      hstep a ha b hb (by rwa [union_comm]) (by rwa [union_comm]) hdis.symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hsub : Icc (0 : ℝ) 1 ⊆ cutReach A₁ A₂ P := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · refine closure_subset_iff_isClosed.1 fun t ht => ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc ht
      refine ⟨?_, htI⟩
      by_cases ht₁ : t ∈ A₁
      · exact mem_cutReach_of_mem_closure_left h₂ hd hstep ht ht₁
      by_cases ht₂ : t ∈ A₂
      · rw [cutReach_comm] at ht ⊢
        exact mem_cutReach_of_mem_closure_left h₁ hd.symm hstep' ht ht₂
      -- a limit outside both sets
      have htA : t ∉ A₁ ∪ A₂ := fun h => h.elim ht₁ ht₂
      obtain ⟨l, u, htlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
        ((h₁.union h₂).isOpen_compl.mem_nhds htA)
      obtain ⟨x, hxlu, ⟨t', ht', ht'A, hPt', hdis⟩, hxI⟩ :=
        mem_closure_iff_nhds.1 ht _ (Ioo_mem_nhds htlu.1 htlu.2)
      refine ⟨x, hxI, hlu hxlu, hstep t' ht' x hxI ht'A (hlu hxlu) hdis hPt', Or.inl ?_⟩
      exact disjoint_left.2 fun y hy hyA =>
        hlu (ordConnected_Ioo.uIcc_subset hxlu htlu hy) (Or.inl hyA)
    · exact ⟨0, h01, h0, hP, Or.inl (disjoint_left.2 fun y hy hyA => by
        rw [uIcc_self, mem_singleton_iff] at hy
        exact h0 (Or.inl (hy ▸ hyA)))⟩
    · rintro x ⟨hxS, hxI⟩ y hy
      have hxI' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
      by_cases hx₁ : x ∈ A₁
      · exact exists_mem_cutReach_of_mem_left h₂ hd hxS hx₁ hy
      by_cases hx₂ : x ∈ A₂
      · rw [cutReach_comm] at hxS ⊢
        exact exists_mem_cutReach_of_mem_left h₁ hd.symm hxS hx₂ hy
      -- a time outside both sets: the property holds there, and nearby times are reached from it
      have hxA : x ∉ A₁ ∪ A₂ := fun h => h.elim hx₁ hx₂
      obtain ⟨t', ht', ht'A, hPt', hdis⟩ := hxS
      have hPx : P x := hstep t' ht' x hxI' ht'A hxA hdis hPt'
      obtain ⟨l, u, hxlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
        ((h₁.union h₂).isOpen_compl.mem_nhds hxA)
      obtain ⟨z, hxz, hzy, hzu⟩ : ∃ z, x < z ∧ z ≤ y ∧ z < u :=
        ⟨min y ((x + u) / 2), lt_min hy (by linarith [hxlu.2]), min_le_left _ _,
          lt_of_le_of_lt (min_le_right _ _) (by linarith [hxlu.2])⟩
      refine ⟨z, ⟨x, hxI', hxA, hPx, Or.inl ?_⟩, hxz, hzy⟩
      exact disjoint_left.2 fun w hw hwA =>
        hlu (ordConnected_Ioo.uIcc_subset hxlu ⟨hxlu.1.trans hxz, hzu⟩ hw) (Or.inl hwA)
  obtain ⟨t', ht', ht'A, hPt', hdis⟩ := hsub (right_mem_Icc.2 zero_le_one)
  exact hstep t' ht' 1 (right_mem_Icc.2 zero_le_one) ht'A h1 hdis hPt'

end Skein

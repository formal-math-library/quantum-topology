/-
Coordinates of points by chains of labels of cells.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn

/-!
# Chain coordinates

A set is labelled by cells if each point has a label in a partial order, each label has a marked
point, open segments keep the label of the larger end, and every ray from a marked point through
another point of its cell leaves the cell at a point of smaller label.  Then every point is in
exactly one way a combination with positive weights of the marks of a chain of labels.  So a map
given in these coordinates by prescribed images of the marks is continuous, with one affine piece
for each chain.

## Main definitions

* `LowDimensionalTopology.Tower.IsCellLabelling`: labels and marks of cells.
* `LowDimensionalTopology.Tower.IsChainWeight`: weights supported on a chain of labels.

## Main results

* `LowDimensionalTopology.Tower.IsCellLabelling.existsUnique_weight`: the coordinates of a point.
* `LowDimensionalTopology.Tower.IsCellLabelling.hasPiecesOn`: maps given on the marks have few pieces.
* `LowDimensionalTopology.Tower.IsCellLabelling.continuousOn`: maps given on the marks are continuous.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E L : Type*} [PartialOrder L]

/-- Weights with sum one on a chain of labels of points of `C`. -/
def IsChainWeight (C : Set E) (l : E → L) (w : L →₀ ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ w.sum (fun _ a => a) = 1 ∧ (w.support : Set L) ⊆ l '' C ∧
    IsChain (· ≤ ·) (w.support : Set L)

namespace IsChainWeight

variable {C : Set E} {l : E → L} {w : L →₀ ℝ}

theorem support_nonempty (hw : IsChainWeight C l w) : w.support.Nonempty := by
  by_contra h
  have := hw.2.1
  rw [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.1 h] at this
  simp at this

/-- The support has a greatest label. -/
theorem exists_isGreatest (hw : IsChainWeight C l w) :
    ∃ s, IsGreatest (w.support : Set L) s := by
  obtain ⟨s, hs, hmax⟩ := w.support.exists_maximal hw.support_nonempty
  refine ⟨s, hs, fun t ht => ?_⟩
  rcases hw.2.2.2.total ht hs with h | h
  · exact h
  · exact hmax ht h

/-- Weights split off the greatest label of the support. -/
theorem exists_split (hw : IsChainWeight C l w) {s : L}
    (hs : IsGreatest (w.support : Set L) s) :
    w = Finsupp.single s 1 ∨ ∃ (a : ℝ) (v : L →₀ ℝ), 0 < a ∧ a < 1 ∧ IsChainWeight C l v ∧
      (∀ u ∈ v.support, u < s) ∧ v.support.card < w.support.card ∧
      w = Finsupp.single s a + (1 - a) • v := by
  classical
  have hsum : w s + ∑ u ∈ (w.erase s).support, w u = 1 := by
    rw [Finsupp.support_erase, Finset.add_sum_erase _ _ hs.1]
    exact hw.2.1
  have hpos : 0 < w s := lt_of_le_of_ne (hw.1 s) (Ne.symm (Finsupp.mem_support_iff.1 hs.1))
  by_cases hne : w.erase s = 0
  · left
    rw [hne] at hsum
    rw [← Finsupp.single_add_erase s w, hne]
    simp_all
  · obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 hne
    have h0 : ∀ u ∈ (w.erase s).support, 0 < w u := fun u hu =>
      lt_of_le_of_ne (hw.1 u) (Ne.symm (Finsupp.mem_support_iff.1
        (Finset.mem_of_mem_erase (Finsupp.support_erase (f := w) ▸ hu))))
    have hlt : w s < 1 := by
      linarith [Finset.sum_pos h0 ⟨u, hu⟩]
    have ha : (1 - w s) ≠ 0 := by linarith
    have hsupp : ((1 - w s)⁻¹ • w.erase s).support = w.support.erase s := by
      rw [Finsupp.support_smul_eq (inv_ne_zero ha), Finsupp.support_erase]
    refine .inr ⟨w s, (1 - w s)⁻¹ • w.erase s, hpos, hlt, ⟨fun t => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_apply]
      have : 0 ≤ (1 - w s)⁻¹ := inv_nonneg.2 (by linarith)
      split_ifs
      · simp
      · exact mul_nonneg this (hw.1 t)
    · rw [Finsupp.sum, hsupp]
      have : ∀ t ∈ w.support.erase s, ((1 - w s)⁻¹ • w.erase s) t = (1 - w s)⁻¹ * w t :=
        fun t ht => by simp [Finsupp.erase_ne (Finset.ne_of_mem_erase ht)]
      rw [Finsupp.support_erase] at hsum
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, inv_mul_eq_one₀ ha]
      linarith
    · rw [hsupp, Finset.coe_erase]
      exact sdiff_subset.trans hw.2.2.1
    · rw [hsupp, Finset.coe_erase]
      exact hw.2.2.2.mono sdiff_subset
    · intro t ht
      rw [hsupp, Finset.mem_erase] at ht
      exact lt_of_le_of_ne (hs.2 ht.2) ht.1
    · rw [hsupp]
      exact Finset.card_erase_lt_of_mem hs.1
    · rw [smul_inv_smul₀ ha, Finsupp.single_add_erase]

end IsChainWeight

section Module

variable [AddCommGroup E] [Module ℝ E] {C : Set E} {l : E → L} {p : L → E}

/-- Labels of the points of `C` with a marked point for each label: segments keep the label of
their larger end until the other end, and rays from a mark leave its cell at a smaller label. -/
structure IsCellLabelling (C : Set E) (l : E → L) (p : L → E) : Prop where
  /-- The mark of a label is a point of that label. -/
  mark : ∀ x ∈ C, p (l x) ∈ C ∧ l (p (l x)) = l x
  /-- A segment keeps the label of its larger end until the other end. -/
  segment : ∀ x ∈ C, ∀ y ∈ C, l y ≤ l x → ∀ t ∈ Ico (0 : ℝ) 1,
    (1 - t) • x + t • y ∈ C ∧ l ((1 - t) • x + t • y) = l x
  /-- The ray from the mark through a point reaches a point of smaller label. -/
  exit : ∀ x ∈ C, x ≠ p (l x) → ∃ r : ℝ, 1 < r ∧
    (1 - r) • p (l x) + r • x ∈ C ∧ l ((1 - r) • p (l x) + r • x) < l x
  /-- Below each label are finitely many labels. -/
  finite_below : ∀ x ∈ C, (l '' C ∩ Iic (l x)).Finite

theorem sum_smul_eq {L W : Type*} [AddCommGroup W] [Module ℝ W] (q : L → W) (w : L →₀ ℝ) :
    w.sum (fun s a => a • q s) = Finsupp.linearCombination ℝ q w :=
  (Finsupp.linearCombination_apply ℝ w).symm

namespace IsCellLabelling

variable (hl : IsCellLabelling C l p)
include hl

theorem mark_of_mem {s : L} (hs : s ∈ l '' C) : p s ∈ C ∧ l (p s) = s := by
  obtain ⟨x, hx, rfl⟩ := hs
  exact hl.mark x hx

/-- **Points with chain weights.**  A combination of the marks of a chain lies in the set and has
the greatest label of the chain. -/
theorem mem_of_isChainWeight {w : L →₀ ℝ} (hw : IsChainWeight C l w) {s : L}
    (hs : IsGreatest (w.support : Set L) s) :
    w.sum (fun t a => a • p t) ∈ C ∧ l (w.sum fun t a => a • p t) = s := by
  induction hn : w.support.card using Nat.strong_induction_on generalizing w s with
  | _ n ih =>
    subst hn
    have hps := hl.mark_of_mem (hw.2.2.1 hs.1)
    rcases hw.exists_split hs with rfl | ⟨a, v, ha0, ha1, hv, hlt, hcard, rfl⟩
    · simpa using hps
    · obtain ⟨u, hu⟩ := hv.exists_isGreatest
      obtain ⟨hyC, hly⟩ := ih _ hcard hv hu rfl
      have key := hl.segment _ hps.1 _ hyC (by rw [hps.2, hly]; exact (hlt u hu.1).le) (1 - a)
        ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel, hps.2] at key
      simpa only [sum_smul_eq, map_add, map_smul, Finsupp.linearCombination_single] using key

/-- The label of a point is the greatest label of its weights. -/
theorem isGreatest_support {w : L →₀ ℝ} (hw : IsChainWeight C l w) :
    IsGreatest (w.support : Set L) (l (w.sum fun t a => a • p t)) := by
  obtain ⟨s, hs⟩ := hw.exists_isGreatest
  rwa [(hl.mem_of_isChainWeight hw hs).2]

/-- Two chain weights of one point are equal. -/
theorem weight_unique {w w' : L →₀ ℝ} (hw : IsChainWeight C l w) (hw' : IsChainWeight C l w')
    (h : w.sum (fun t a => a • p t) = w'.sum fun t a => a • p t) : w = w' := by
  induction hn : w.support.card using Nat.strong_induction_on generalizing w w' with
  | _ n ih =>
    subst hn
    have hgw := hl.isGreatest_support hw
    have hgw' := hl.isGreatest_support hw'
    rw [h] at hgw
    obtain ⟨s, hs⟩ : ∃ s, l (w'.sum fun t a => a • p t) = s := ⟨_, rfl⟩
    rw [hs] at hgw hgw'
    have hps := hl.mark_of_mem (hw.2.2.1 hgw.1)
    rw [sum_smul_eq, sum_smul_eq] at h
    -- a point with weight `a < 1` at `s` is not the mark of `s`
    have hmark : ∀ (a : ℝ) (v : L →₀ ℝ), a < 1 → IsChainWeight C l v → (∀ u ∈ v.support, u < s) →
        p s ≠ Finsupp.linearCombination ℝ p (Finsupp.single s a + (1 - a) • v) := by
      intro a v ha hv hlt heq
      obtain ⟨u, hu⟩ := hv.exists_isGreatest
      have hly := (hl.mem_of_isChainWeight hv hu).2
      rw [sum_smul_eq] at hly
      rw [map_add, map_smul, Finsupp.linearCombination_single] at heq
      have h0 : (1 - a) • (Finsupp.linearCombination ℝ p v - p s) = 0 := by
        rw [smul_sub, sub_eq_zero]
        calc (1 - a) • Finsupp.linearCombination ℝ p v
            = a • p s + (1 - a) • Finsupp.linearCombination ℝ p v - a • p s := by module
          _ = p s - a • p s := by rw [← heq]
          _ = (1 - a) • p s := by module
      rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
      rcases h0 with h0 | h0
      · linarith
      · rw [h0, hps.2] at hly
        exact (hlt u hu.1).ne hly.symm
    rcases hw.exists_split hgw with hw1 | ⟨a, v, -, ha, hv, hlt, hcard, hweq⟩ <;>
      rcases hw'.exists_split hgw' with hw2 | ⟨a', v', -, ha', hv', hlt', -, hweq'⟩
    · rw [hw1, hw2]
    · refine absurd ?_ (hmark a' v' ha' hv' hlt')
      rw [← hweq', ← h, hw1]
      simp
    · refine absurd ?_ (hmark a v ha hv hlt)
      rw [← hweq, h, hw2]
      simp
    · obtain ⟨u, hu⟩ := hv.exists_isGreatest
      obtain ⟨u', hu'⟩ := hv'.exists_isGreatest
      obtain ⟨hyC, hly⟩ := hl.mem_of_isChainWeight hv hu
      obtain ⟨hyC', hly'⟩ := hl.mem_of_isChainWeight hv' hu'
      rw [sum_smul_eq] at hyC hly hyC' hly'
      rw [hweq, hweq', map_add, map_add, map_smul, map_smul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single] at h
      -- both points are on one ray from the mark, so neither is before the other
      have ray : ∀ (b b' : ℝ) (y y' : E), b < 1 → b' < 1 → y' ∈ C → l y' < s →
          b • p s + (1 - b) • y = b' • p s + (1 - b') • y' → l y < s → ¬ b < b' := by
        intro b b' y y' hb hb' hy' hly' heq hly hbb
        have ht : (1 - b') / (1 - b) < 1 := by rw [div_lt_one] <;> linarith
        have key := hl.segment _ hps.1 _ hy' (by rw [hps.2]; exact hly'.le) _
          ⟨div_nonneg (by linarith) (by linarith), ht⟩
        have hy : y = (1 - (1 - b') / (1 - b)) • p s + ((1 - b') / (1 - b)) • y' := by
          have hb0 : 1 - b ≠ 0 := by linarith
          refine smul_right_injective E hb0 ?_
          simp only [smul_add, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hb0]
          calc (1 - b) • y = b • p s + (1 - b) • y - b • p s := by module
            _ = b' • p s + (1 - b') • y' - b • p s := by rw [heq]
            _ = _ := by module
        rw [← hy, hps.2] at key
        exact hly.ne key.2
      have hus : u < s := hlt u hu.1
      have hus' : u' < s := hlt' u' hu'.1
      rcases lt_trichotomy a a' with hlt2 | heq | hgt
      · exact absurd hlt2 (ray a a' _ _ ha ha' hyC' (hly' ▸ hus') h (hly ▸ hus))
      · subst heq
        have ha0 : (1 - a) ≠ 0 := by linarith
        have := smul_right_injective E ha0 (add_left_cancel h)
        rw [hweq, hweq', ih _ hcard hv hv' (by rwa [sum_smul_eq, sum_smul_eq]) rfl]
      · exact absurd hgt (ray a' a _ _ ha' ha hyC (hly ▸ hus) h.symm (hly' ▸ hus'))

/-- **Chain coordinates.**  A point is a combination of the marks of a chain in exactly one
way. -/
theorem existsUnique_weight {x : E} (hx : x ∈ C) :
    ∃! w : L →₀ ℝ, IsChainWeight C l w ∧ w.sum (fun s a => a • p s) = x := by
  classical
  suffices h : ∃ w, IsChainWeight C l w ∧ w.sum (fun s a => a • p s) = x from
    let ⟨w, hw⟩ := h
    ⟨w, hw, fun w' hw' => hl.weight_unique hw'.1 hw.1 (hw'.2.trans hw.2.symm)⟩
  induction hn : (l '' C ∩ Iic (l x)).ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hxp : x = p (l x)
    · refine ⟨Finsupp.single (l x) 1, ⟨fun s => ?_, by simp, ?_, ?_⟩, by simpa using hxp.symm⟩
      · rw [Finsupp.single_apply]; split_ifs <;> norm_num
      · simpa using mem_image_of_mem l hx
      · simp
    · obtain ⟨r, hr, hz, hlz⟩ := hl.exit x hx hxp
      have hlt : (l '' C ∩ Iic (l ((1 - r) • p (l x) + r • x))).ncard < n := hn ▸
        ncard_lt_ncard ((Set.ssubset_iff_of_subset (inter_subset_inter_right _
          (Iic_subset_Iic.2 hlz.le))).2
            ⟨l x, ⟨mem_image_of_mem l hx, self_mem_Iic⟩, fun h => hlz.not_ge h.2⟩)
          (hl.finite_below x hx)
      obtain ⟨v, hv, hvz⟩ := ih _ hlt hz rfl
      have hb : ∀ t ∈ v.support, t < l x := fun t ht => by
        have := (hl.isGreatest_support hv).2 ht
        rw [hvz] at this
        exact this.trans_lt hlz
      have hnot : l x ∉ v.support := fun h => lt_irrefl _ (hb _ h)
      have hr0 : r ≠ 0 := by linarith
      have hc : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr)
      have hsupp : (Finsupp.single (l x) (1 - r⁻¹) + r⁻¹ • v).support = insert (l x) v.support := by
        rw [Finsupp.support_add_eq, Finsupp.support_single _ hc.ne',
          Finsupp.support_smul_eq (inv_ne_zero hr0), Finset.insert_eq]
        rw [Finsupp.support_single _ hc.ne', Finsupp.support_smul_eq (inv_ne_zero hr0),
          Finset.disjoint_singleton_left]
        exact hnot
      refine ⟨Finsupp.single (l x) (1 - r⁻¹) + r⁻¹ • v, ⟨fun s => ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        have := mul_nonneg (inv_nonneg.2 (zero_le_one.trans hr.le)) (hv.1 s)
        split_ifs <;> linarith
      · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
          Finsupp.sum_smul_index fun _ => rfl, Finsupp.sum_single_index rfl]
        have : (v.sum fun _ a => r⁻¹ * a) = r⁻¹ * v.sum fun _ a => a := by
          rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        rw [this, hv.2.1]
        ring
      · rw [hsupp, Finset.coe_insert]
        exact insert_subset (mem_image_of_mem l hx) hv.2.2.1
      · rw [hsupp, Finset.coe_insert]
        exact hv.2.2.2.insert fun t ht _ => .inr (hb t ht).le
      · rw [sum_smul_eq] at hvz
        rw [sum_smul_eq, map_add, map_smul, Finsupp.linearCombination_single, hvz, smul_add,
          smul_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul, ← add_assoc, ← add_smul,
          mul_sub, mul_one, inv_mul_cancel₀ hr0]
        simp

/-- The marks of a chain are affinely independent. -/
theorem linearIndepOn_mark {T : Set L} (hT : T ⊆ l '' C) (hchain : IsChain (· ≤ ·) T) :
    LinearIndepOn ℝ (fun s => (p s, (1 : ℝ))) T := by
  classical
  refine linearIndepOn_iff.2 fun c hc h0 => by_contra fun hne => ?_
  rw [Finsupp.mem_supported] at hc
  have h1 := congrArg (LinearMap.fst ℝ E ℝ) h0
  have h2 := congrArg (LinearMap.snd ℝ E ℝ) h0
  rw [map_zero, Finsupp.apply_linearCombination] at h1 h2
  change Finsupp.linearCombination ℝ p c = 0 at h1
  change Finsupp.linearCombination ℝ (fun _ : L => (1 : ℝ)) c = 0 at h2
  have hsne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  have hn : (0 : ℝ) < c.support.card := Nat.cast_pos.2 hsne.card_pos
  have hM : 0 < ∑ s ∈ c.support, |c s| :=
    Finset.sum_pos (fun s hs => abs_pos.2 (Finsupp.mem_support_iff.1 hs)) hsne
  let u : L →₀ ℝ := Finsupp.indicator c.support fun _ _ => (c.support.card : ℝ)⁻¹
  let k : ℝ := ((c.support.card : ℝ) * ∑ s ∈ c.support, |c s|)⁻¹
  have hk : 0 < k := inv_pos.2 (mul_pos hn hM)
  have hu1 : Finsupp.linearCombination ℝ (fun _ : L => (1 : ℝ)) u = 1 := by
    rw [← sum_smul_eq, Finsupp.sum_of_support_subset u (Finsupp.support_indicator_subset _ _)
      (fun _ a => a • (1 : ℝ)) (fun _ _ => zero_smul ℝ _),
      Finset.sum_congr rfl (g := fun _ => (c.support.card : ℝ)⁻¹) fun s hs => by
        simp only [u, Finsupp.indicator_of_mem hs, smul_eq_mul, mul_one]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hw : ∀ v : L →₀ ℝ, (∀ s, 0 ≤ v s) → v.support ⊆ c.support →
      Finsupp.linearCombination ℝ (fun _ : L => (1 : ℝ)) v = 1 → IsChainWeight C l v := by
    refine fun v h0 hsub h1 => ⟨h0, ?_, (Finset.coe_subset.2 hsub).trans (hc.trans hT),
      hchain.mono ((Finset.coe_subset.2 hsub).trans hc)⟩
    simpa [← sum_smul_eq] using h1
  have hu0 : ∀ s, 0 ≤ u s := fun s => by
    simp only [u, Finsupp.indicator_apply]
    split_ifs <;> positivity
  have hv := hw (u + k • c) (fun s => ?_)
    (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_indicator_subset _ _)
      Finsupp.support_smul))
    (by rw [map_add, map_smul, h2, hu1, smul_zero, add_zero])
  · have := hl.weight_unique hv (hw u hu0 (Finsupp.support_indicator_subset _ _) hu1)
      (by rw [sum_smul_eq, sum_smul_eq, map_add, map_smul, h1, smul_zero, add_zero])
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim hk.ne' hne
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hs : s ∈ c.support
    · have hle : k * |c s| ≤ (c.support.card : ℝ)⁻¹ := by
        rw [show (c.support.card : ℝ)⁻¹ = k * ∑ t ∈ c.support, |c t| by
          simp only [k]; field_simp]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun t _ => abs_nonneg (c t)) hs) hk.le
      simp only [u, Finsupp.indicator_of_mem hs]
      have := mul_le_mul_of_nonneg_left (neg_abs_le (c s)) hk.le
      linarith
    · simp [u, Finsupp.indicator_of_notMem hs, Finsupp.notMem_support_iff.1 hs]

end IsCellLabelling

end Module

section Pieces

omit [PartialOrder L] in
theorem sum_indicator {V : Type*} [AddCommMonoid V] {T : Finset L} (u : T → ℝ) (F : L → ℝ → V)
    (hF : ∀ s, F s 0 = 0) :
    (Finsupp.indicator T fun s hs => u ⟨s, hs⟩).sum F = ∑ t : T, F t (u t) := by
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) F fun s _ => hF s,
    ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun t _ => by rw [Finsupp.indicator_of_mem t.2]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C : Set E} {l : E → L} {p : L → E} {q : L → W} {g : E → W}

namespace IsCellLabelling

variable (hl : IsCellLabelling C l p)
  (hg : ∀ x ∈ C, ∀ w : L →₀ ℝ, IsChainWeight C l w → w.sum (fun s a => a • p s) = x →
    g x = w.sum fun s a => a • q s)
include hl hg

/-- **Maps given on the marks** have one piece for each chain of labels. -/
theorem hasPiecesOn (hfin : (l '' C).Finite) {M : ℕ} (hM : (l '' C).ncard ≤ M) :
    HasPiecesOn (2 ^ M) g C := by
  classical
  have hA : ∀ T : Finset L, (T : Set L) ⊆ l '' C → IsChain (· ≤ ·) (T : Set L) →
      ∃ A : E →ᵃ[ℝ] W, ∀ x ∈ C, ∀ w : L →₀ ℝ, IsChainWeight C l w → w.support ⊆ T →
        w.sum (fun s a => a • p s) = x → g x = A x := by
    intro T hT hchain
    have hli : LinearIndependent ℝ fun t : T => (p t, (1 : ℝ)) := hl.linearIndepOn_mark hT hchain
    obtain ⟨F, hF⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℝ fun t => q t.1)
    have hFt : ∀ t : T, F (p t, 1) = q t := fun t => by
      have := LinearMap.congr_fun hF (Module.Basis.span hli t)
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
        Module.Basis.span_apply] at this
      exact this
    refine ⟨F.toAffineMap.comp ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E 1)),
      fun x hx w hw hwT hwx => ?_⟩
    show g x = F (x, 1)
    have hx1 : (x, (1 : ℝ)) = ∑ t ∈ w.support, w t • (p t, (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simpa [Prod.fst_sum, Finsupp.sum] using hwx.symm
      · simpa [Prod.snd_sum, Finsupp.sum] using hw.2.1.symm
    rw [hg x hx w hw hwx, hx1, map_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun t ht => by rw [map_smul, hFt ⟨t, hwT ht⟩]
  have : Nonempty (E →ᵃ[ℝ] W) := ⟨AffineMap.const ℝ E 0⟩
  choose! A hA using hA
  let P := hfin.toFinset.powerset
  have hP : HasPiecesOn P.card g C := ⟨fun i => A (P.equivFin.symm i).1, fun x hx => by
    obtain ⟨w, ⟨hw, hwx⟩, -⟩ := hl.existsUnique_weight hx
    have hmem : w.support ∈ P := Finset.mem_powerset.2 fun t ht =>
      hfin.mem_toFinset.2 (hw.2.2.1 ht)
    exact ⟨P.equivFin ⟨_, hmem⟩,
      by simpa using hA _ hw.2.2.1 hw.2.2.2 x hx w hw (subset_refl _) hwx⟩⟩
  refine hP.mono ?_
  rw [Finset.card_powerset, ← ncard_eq_toFinset_card _ hfin]
  exact Nat.pow_le_pow_right two_pos hM

/-- **Maps given on the marks** are continuous. -/
theorem continuousOn (hfin : (l '' C).Finite) : ContinuousOn g C := by
  classical
  let I := {T : Finset L // T ∈ hfin.toFinset.powerset ∧ IsChain (· ≤ ·) (T : Set L)}
  have : Finite I := Finite.of_injective
    (fun T : I => (⟨T.1, T.2.1⟩ : hfin.toFinset.powerset))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  let φ : (T : I) → (T.1 → ℝ) → E := fun T u => ∑ t, u t • p t
  let ψ : (T : I) → (T.1 → ℝ) → W := fun T u => ∑ t, u t • q t
  have hφψ : ∀ T : I, ∀ u ∈ stdSimplex ℝ T.1, φ T u ∈ C ∧ g (φ T u) = ψ T u := by
    intro T u hu
    let w : L →₀ ℝ := Finsupp.indicator T.1 fun s hs => u ⟨s, hs⟩
    have hsub : (w.support : Set L) ⊆ T.1 :=
      Finset.coe_subset.2 (Finsupp.support_indicator_subset _ _)
    have hw : IsChainWeight C l w := by
      refine ⟨fun s => ?_, ?_, fun s hs => ?_, T.2.2.mono hsub⟩
      · simp only [w, Finsupp.indicator_apply]
        split_ifs with h
        exacts [hu.1 _, le_rfl]
      · rw [sum_indicator _ _ fun _ => rfl]; exact hu.2
      · exact hfin.mem_toFinset.1 (Finset.mem_powerset.1 T.2.1 (hsub hs))
    obtain ⟨s, hs⟩ := hw.exists_isGreatest
    have hmem := (hl.mem_of_isChainWeight hw hs).1
    have hp : w.sum (fun t a => a • p t) = φ T u :=
      sum_indicator u (fun t a => a • p t) fun t => zero_smul ℝ (p t)
    rw [hp] at hmem
    exact ⟨hmem, (hg _ hmem w hw hp).trans
      (sum_indicator u (fun t a => a • q t) fun t => zero_smul ℝ (q t))⟩
  have hφ : ∀ T, Continuous (φ T) := fun T =>
    continuous_finsetSum _ fun t _ => (continuous_apply t).smul continuous_const
  have hψ : ∀ T, Continuous (ψ T) := fun T =>
    continuous_finsetSum _ fun t _ => (continuous_apply t).smul continuous_const
  have hC : C = ⋃ T, φ T '' stdSimplex ℝ T.1 := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun T => ?_)
    · obtain ⟨w, ⟨hw, hwx⟩, -⟩ := hl.existsUnique_weight hx
      refine mem_iUnion.2 ⟨⟨w.support, Finset.mem_powerset.2 fun t ht =>
        hfin.mem_toFinset.2 (hw.2.2.1 ht), hw.2.2.2⟩, fun t => w t, ⟨fun t => hw.1 t, ?_⟩, ?_⟩
      · show ∑ t : w.support, w t = 1
        rw [Finset.sum_coe_sort w.support fun t => w t]; exact hw.2.1
      · show ∑ t : w.support, w t • p t = x
        rw [Finset.sum_coe_sort w.support fun t => w t • p t]; exact hwx
    · rintro _ ⟨u, hu, rfl⟩
      exact (hφψ T u hu).1
  rw [hC]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun T => ((isCompact_stdSimplex ℝ T.1).image (hφ T)).isClosed) fun T => ?_
  refine continuousOn_iff_isClosed.2 fun F hF =>
    ⟨φ T '' (stdSimplex ℝ T.1 ∩ ψ T ⁻¹' F),
      (((isCompact_stdSimplex ℝ T.1).inter_right (hF.preimage (hψ T))).image (hφ T)).isClosed, ?_⟩
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨hxF, u, hu, rfl⟩
    exact ⟨⟨u, ⟨hu, by rw [mem_preimage, ← (hφψ T u hu).2]; exact hxF⟩, rfl⟩, u, hu, rfl⟩
  · rintro ⟨⟨u, ⟨hu, huF⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, (hφψ T u hu).2]; exact huF, u, hu, rfl⟩

end IsCellLabelling

end Pieces

end LowDimensionalTopology.Tower

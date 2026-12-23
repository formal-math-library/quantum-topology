/-
Barycentric coordinates in the subdivision of a simplex, by a formula.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Weights of the barycentric subdivision

A point of a simplex with weights `w` on the vertices `S` has in the barycentric subdivision, at
the centre of a face `c`, the weight `|c|` times the excess of the least weight on `c` over the
largest outside, if this is positive.  The faces of positive weight are nested, the new weights
give back the old ones, and nested weights are recovered by the formula.

## Main definitions

* `LowDimensionalTopology.Tower.outerBound`, `LowDimensionalTopology.Tower.secondWeight`.

## Main results

* `LowDimensionalTopology.Tower.secondWeight_nested`, `LowDimensionalTopology.Tower.sum_secondWeight_div`,
  `LowDimensionalTopology.Tower.sum_secondWeight`, `LowDimensionalTopology.Tower.secondWeight_sum_indicator`.
-/

open Finset

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α] {S c d : Finset α} {w : α → ℝ}

/-- The largest weight outside a face, or zero. -/
def outerBound (S : Finset α) (w : α → ℝ) (c : Finset α) : ℝ :=
  (S \ c).fold max 0 w

/-- The weight of the centre of the face `c`. -/
def secondWeight (S : Finset α) (w : α → ℝ) (c : Finset α) : ℝ :=
  if h : c.Nonempty then c.card * max 0 (c.inf' h w - outerBound S w c) else 0

theorem outerBound_nonneg : 0 ≤ outerBound S w c :=
  (le_fold_max _).2 (.inl le_rfl)

theorem le_outerBound {a : α} (ha : a ∈ S) (hac : a ∉ c) : w a ≤ outerBound S w c :=
  (le_fold_max _).2 (.inr ⟨a, mem_sdiff.2 ⟨ha, hac⟩, le_rfl⟩)

theorem secondWeight_nonneg : 0 ≤ secondWeight S w c := by
  rw [secondWeight]
  split_ifs
  · positivity
  · rfl

/-- A face of positive weight has its weights above those outside. -/
theorem outerBound_lt_of_secondWeight_pos (h : 0 < secondWeight S w c) :
    c.Nonempty ∧ ∀ a ∈ c, outerBound S w c < w a := by
  rw [secondWeight] at h
  split_ifs at h with hc
  · refine ⟨hc, fun a ha => ?_⟩
    by_contra hle
    have : c.inf' hc w - outerBound S w c ≤ 0 := by
      linarith [inf'_le w ha, not_lt.1 hle]
    simp [max_eq_left this] at h
  · exact absurd h (lt_irrefl 0)

/-- **The faces of positive weight are nested.** -/
theorem secondWeight_nested (hc : c ⊆ S) (hd : d ⊆ S) (h : 0 < secondWeight S w c)
    (h' : 0 < secondWeight S w d) : c ⊆ d ∨ d ⊆ c := by
  by_contra hn
  rw [not_or, not_subset, not_subset] at hn
  obtain ⟨⟨a, hac, had⟩, b, hbd, hbc⟩ := hn
  linarith [(outerBound_lt_of_secondWeight_pos h).2 a hac,
    (outerBound_lt_of_secondWeight_pos h').2 b hbd, le_outerBound (w := w) (c := d) (hc hac) had,
    le_outerBound (w := w) (c := c) (hd hbd) hbc]

/-- A face of positive weight has positive weights. -/
theorem pos_of_secondWeight_pos (h : 0 < secondWeight S w c) {a : α} (ha : a ∈ c) : 0 < w a :=
  outerBound_nonneg.trans_lt ((outerBound_lt_of_secondWeight_pos h).2 a ha)

/-- Two weights with the same bounds. -/
theorem secondWeight_congr {w' : α → ℝ} (hc : c ⊆ S) (h : ∀ a ∈ S, w a = w' a) :
    secondWeight S w c = secondWeight S w' c := by
  have ho : outerBound S w c = outerBound S w' c :=
    fold_congr fun a ha => h a (mem_sdiff.1 ha).1
  rw [secondWeight, secondWeight]
  split_ifs with hne
  · rw [ho, inf'_congr hne rfl fun a ha => h a (hc ha)]
  · rfl

/-- **The new weights give back the old ones.** -/
theorem sum_secondWeight_div (hw : ∀ a ∈ S, 0 ≤ w a) {a : α} (ha : a ∈ S) :
    ∑ c ∈ S.powerset.filter (a ∈ ·), secondWeight S w c / c.card = w a := by
  induction hn : (S.filter fun b => w b ≠ 0).card using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    rcases (S.filter fun b => w b ≠ 0).eq_empty_or_nonempty with he | hT
    · have hzero : ∀ b ∈ S, w b = 0 := fun b hb => by
        by_contra hb'
        exact Finset.eq_empty_iff_forall_notMem.1 he b (mem_filter.2 ⟨hb, hb'⟩)
      rw [hzero a ha]
      refine sum_eq_zero fun c hc => ?_
      rw [mem_filter, mem_powerset] at hc
      rw [le_antisymm (not_lt.1 fun h => (pos_of_secondWeight_pos h hc.2).ne'
        (hzero a ha)) secondWeight_nonneg, zero_div]
    · set T := S.filter fun b => w b ≠ 0 with hTdef
      obtain ⟨b₀, hb₀, hmin⟩ := T.exists_min_image w hT
      have hb₀' := mem_filter.1 hb₀
      have hm : 0 < w b₀ := (hw b₀ hb₀'.1).lt_of_ne' hb₀'.2
      let w' : α → ℝ := fun b => if b ∈ T then w b - w b₀ else w b
      have hw' : ∀ b ∈ S, 0 ≤ w' b := fun b hb => by
        dsimp only [w']
        split_ifs with hbT
        · linarith [hmin b hbT]
        · exact hw b hb
      have hT' : ∀ b ∈ S, w' b ≠ 0 → b ∈ T.erase b₀ := fun b hb hb' => by
        by_cases hbT : b ∈ T
        · refine mem_erase.2 ⟨?_, hbT⟩
          rintro rfl
          simp [w', hbT] at hb'
        · refine absurd ?_ hb'
          simp only [w', if_neg hbT]
          by_contra h0
          exact hbT (mem_filter.2 ⟨hb, h0⟩)
      have hlt : (S.filter fun b => w' b ≠ 0).card < n :=
        (card_le_card fun b hb => hT' b (mem_filter.1 hb).1 (mem_filter.1 hb).2).trans_lt
          (hn ▸ card_erase_lt_of_mem hb₀)
      have hTS : T ⊆ S := filter_subset _ _
      have key : ∀ c ∈ S.powerset, c.Nonempty →
          secondWeight S w c = secondWeight S w' c + if c = T then T.card * w b₀ else 0 := by
        intro c hc hne
        rw [mem_powerset] at hc
        rw [secondWeight, secondWeight, dif_pos hne, dif_pos hne]
        by_cases hcT : c ⊆ T
        · have hinf : c.inf' hne w' = c.inf' hne w - w b₀ := by
            refine le_antisymm ?_ ((le_inf'_iff hne _).2 fun b hb => ?_)
            · obtain ⟨b, hb, he⟩ := exists_mem_eq_inf' hne w
              rw [he]
              exact (inf'_le w' hb).trans_eq (if_pos (hcT hb))
            · simp only [w', if_pos (hcT hb)]
              linarith [inf'_le w hb]
          rcases eq_or_ne c T with rfl | hne'
          · rw [if_pos rfl, hinf]
            have hout : ∀ v : α → ℝ, (∀ b ∈ S, b ∉ T → v b = 0) → outerBound S v T = 0 :=
              fun v hv => le_antisymm ((fold_max_le _).2 ⟨le_rfl, fun b hb =>
                (hv b (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2).le⟩) outerBound_nonneg
            have hzero : ∀ b ∈ S, b ∉ T → w b = 0 := fun b hb hbT => by
              by_contra h0
              exact hbT (mem_filter.2 ⟨hb, h0⟩)
            rw [hout w hzero, hout w' fun b hb hbT => (if_neg hbT).trans (hzero b hb hbT)]
            have : T.inf' hne w = w b₀ :=
              le_antisymm (inf'_le w hb₀) ((le_inf'_iff hne _).2 hmin)
            rw [this, sub_zero, sub_self, sub_zero, max_eq_right hm.le, max_self]
            ring
          · rw [if_neg hne', add_zero, hinf]
            obtain ⟨b₁, hb₁, hb₁c⟩ := exists_of_ssubset (hcT.ssubset_of_ne hne')
            have hout : outerBound S w' c = outerBound S w c - w b₀ := by
              have h1 : w b₀ ≤ outerBound S w c :=
                (hmin b₁ hb₁).trans (le_outerBound (hTS hb₁) hb₁c)
              refine le_antisymm ((fold_max_le _).2 ⟨by linarith, fun b hb => ?_⟩) ?_
              · rw [mem_sdiff] at hb
                have := le_outerBound (w := w) hb.1 hb.2
                dsimp only [w']
                split_ifs with hbT
                · linarith
                · have : w b = 0 := by_contra fun h0 => hbT (mem_filter.2 ⟨hb.1, h0⟩)
                  linarith
              · rw [sub_le_iff_le_add]
                refine (fold_max_le _).2
                  ⟨by linarith [outerBound_nonneg (S := S) (w := w') (c := c)],
                  fun b hb => ?_⟩
                rw [mem_sdiff] at hb
                have h2 := le_outerBound (w := w') hb.1 hb.2
                dsimp only [w'] at h2
                split_ifs at h2 with hbT <;> linarith
            rw [hout]
            congr 2
            ring
        · rw [if_neg fun h : c = T => hcT (h ▸ Subset.rfl), add_zero]
          obtain ⟨b, hb, hbT⟩ := not_subset.1 hcT
          have hb0 : w b = 0 := by_contra fun h0 => hbT (mem_filter.2 ⟨hc hb, h0⟩)
          have h1 : c.inf' hne w - outerBound S w c ≤ 0 := by
            linarith [inf'_le w hb, outerBound_nonneg (S := S) (w := w) (c := c)]
          have h2 : c.inf' hne w' - outerBound S w' c ≤ 0 := by
            linarith [inf'_le w' hb, outerBound_nonneg (S := S) (w := w') (c := c),
              (if_neg hbT : w' b = w b)]
          rw [max_eq_left h1, max_eq_left h2]
      have hsum := ih _ hlt (w := w') hw' rfl
      rw [sum_congr rfl (g := fun c => secondWeight S w' c / c.card +
        if c = T then w b₀ else 0) fun c hc => ?_, sum_add_distrib, hsum, sum_ite_eq']
      · by_cases haT : a ∈ T
        · rw [if_pos (by simp [hTS, haT])]
          simp [w', haT]
        · rw [if_neg (by simp [haT]), add_zero]
          simp [w', haT]
      · rw [mem_filter] at hc
        rw [key c hc.1 ⟨a, hc.2⟩, add_div]
        congr 1
        split_ifs with hcT
        · subst hcT
          have : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hT).ne'
          field_simp
        · simp

/-- **The new weights have the same sum.** -/
theorem sum_secondWeight (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∑ c ∈ S.powerset, secondWeight S w c = ∑ a ∈ S, w a := by
  calc ∑ c ∈ S.powerset, secondWeight S w c
      = ∑ c ∈ S.powerset, ∑ _a ∈ c, secondWeight S w c / c.card := by
        refine sum_congr rfl fun c _ => ?_
        rcases c.eq_empty_or_nonempty with rfl | hc
        · simp [secondWeight]
        · have : (c.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hc).ne'
          rw [sum_const, nsmul_eq_mul]
          field_simp
    _ = ∑ a ∈ S, ∑ c ∈ S.powerset.filter (a ∈ ·), secondWeight S w c / c.card := by
        refine sum_comm' fun c a => ?_
        simp only [mem_powerset, mem_filter]
        exact ⟨fun ⟨h, ha⟩ => ⟨⟨h, ha⟩, h ha⟩, fun ⟨⟨h, ha⟩, _⟩ => ⟨h, ha⟩⟩
    _ = ∑ a ∈ S, w a := sum_congr rfl fun a ha => sum_secondWeight_div hw ha

/-- **Nested weights are recovered by the formula.** -/
theorem secondWeight_sum_indicator {D : Finset (Finset α)} {β : Finset α → ℝ}
    (hD : ∀ d ∈ D, d.Nonempty ∧ d ⊆ S) (hnest : ∀ d ∈ D, ∀ e ∈ D, d ⊆ e ∨ e ⊆ d)
    (hβ : ∀ d ∈ D, 0 ≤ β d) (hc : c ⊆ S)
    (hw : ∀ a ∈ S, w a = ∑ d ∈ D.filter (a ∈ ·), β d / d.card) :
    secondWeight S w c = if c ∈ D then β c else 0 := by
  have hnn : ∀ d ∈ D, 0 ≤ β d / d.card := fun d hd => div_nonneg (hβ d hd) (Nat.cast_nonneg _)
  have hw0 : ∀ a ∈ S, 0 ≤ w a := fun a ha =>
    hw a ha ▸ sum_nonneg fun d hd => hnn d (mem_filter.1 hd).1
  have hmem : ∀ e ∈ D, secondWeight S w e = β e := by
    intro e he
    obtain ⟨hne, heS⟩ := hD e he
    rw [secondWeight, dif_pos hne]
    have hsplit : (D.filter (e ⊆ ·)) = insert e (D.filter (e ⊂ ·)) := by
      ext d
      simp only [mem_filter, mem_insert]
      refine ⟨fun ⟨hd, h⟩ => ?_, ?_⟩
      · rcases h.eq_or_ssubset with h | h
        · exact .inl h.symm
        · exact .inr ⟨hd, h⟩
      · rintro (rfl | ⟨hd, h⟩)
        · exact ⟨he, Subset.rfl⟩
        · exact ⟨hd, h.subset⟩
    have hinf : e.inf' hne w = ∑ d ∈ D.filter (e ⊆ ·), β d / d.card := by
      refine le_antisymm ?_ ((le_inf'_iff hne _).2 fun a ha => hw a (heS ha) ▸
        sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.2
          ⟨(mem_filter.1 hd).1, (mem_filter.1 hd).2 ha⟩)
          fun d hd _ => hnn d (mem_filter.1 hd).1)
      obtain ⟨a, ha, hprop⟩ : ∃ a ∈ e, ∀ d ∈ D, a ∈ d → e ⊆ d := by
        rcases (D.filter (· ⊂ e)).eq_empty_or_nonempty with h0 | h0
        · obtain ⟨a, ha⟩ := hne
          refine ⟨a, ha, fun d hd _ => ?_⟩
          rcases hnest e he d hd with h | h
          · exact h
          · rcases h.eq_or_ssubset with h | h
            · exact h.ge
            · exact absurd (mem_filter.2 ⟨hd, h⟩) (h0 ▸ notMem_empty d)
        · obtain ⟨d₀, hd₀, hmax⟩ := (D.filter (· ⊂ e)).exists_max_image card h0
          obtain ⟨a, ha, had⟩ := exists_of_ssubset (mem_filter.1 hd₀).2
          refine ⟨a, ha, fun d hd hda => ?_⟩
          rcases hnest e he d hd with h | h
          · exact h
          · rcases h.eq_or_ssubset with h | h
            · exact h.ge
            · rcases hnest d hd d₀ (mem_filter.1 hd₀).1 with h' | h'
              · exact absurd (h' hda) had
              · exact absurd (eq_of_subset_of_card_le h' (hmax d (mem_filter.2 ⟨hd, h⟩)) ▸ hda)
                  had
      refine (inf'_le w ha).trans_eq ((hw a (heS ha)).trans (sum_congr ?_ fun _ _ => rfl))
      ext d
      simp only [mem_filter]
      exact ⟨fun ⟨hd, h⟩ => ⟨hd, hprop d hd h⟩, fun ⟨hd, h⟩ => ⟨hd, h ha⟩⟩
    have hout : outerBound S w e = ∑ d ∈ D.filter (e ⊂ ·), β d / d.card := by
      refine le_antisymm ((fold_max_le _).2
        ⟨sum_nonneg fun d hd => hnn d (mem_filter.1 hd).1, fun a ha => ?_⟩) ?_
      · rw [mem_sdiff] at ha
        rw [hw a ha.1]
        refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
          fun d hd _ => hnn d (mem_filter.1 hd).1
        rw [mem_filter] at hd ⊢
        refine ⟨hd.1, ?_⟩
        rcases hnest e he d hd.1 with h | h
        · exact h.ssubset_of_ne fun h' => ha.2 (h' ▸ hd.2)
        · exact absurd (h hd.2) ha.2
      · rcases (D.filter (e ⊂ ·)).eq_empty_or_nonempty with h0 | h0
        · rw [h0, sum_empty]
          exact outerBound_nonneg
        · obtain ⟨d₁, hd₁, hmin⟩ := (D.filter (e ⊂ ·)).exists_min_image card h0
          obtain ⟨hd₁D, hlt⟩ := mem_filter.1 hd₁
          obtain ⟨a, ha, hae⟩ := exists_of_ssubset hlt
          refine le_trans (le_of_eq_of_le ?_ le_rfl) (le_outerBound ((hD _ hd₁D).2 ha) hae)
          rw [hw a ((hD _ hd₁D).2 ha)]
          refine sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [mem_filter]
          refine ⟨fun ⟨hd, h⟩ => ⟨hd, ?_⟩, fun ⟨hd, h⟩ => ⟨hd, ?_⟩⟩
          · rcases hnest d₁ hd₁D d hd with h' | h'
            · exact h' ha
            · exact (eq_of_subset_of_card_le h' (hmin d (mem_filter.2 ⟨hd, h⟩))).ge ha
          · rcases hnest e he d hd with h' | h'
            · exact h'.ssubset_of_ne fun h'' => hae (h'' ▸ h)
            · exact absurd (h' h) hae
    rw [hinf, hout, hsplit, sum_insert (by simp), add_sub_cancel_right,
      max_eq_right (hnn e he)]
    have : (e.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
    field_simp
  by_cases hcD : c ∈ D
  · rw [if_pos hcD, hmem c hcD]
  rw [if_neg hcD]
  have hsum : ∑ e ∈ S.powerset, secondWeight S w e = ∑ e ∈ D, secondWeight S w e := by
    rw [sum_secondWeight hw0, sum_congr rfl hmem, sum_congr rfl hw]
    calc ∑ a ∈ S, ∑ d ∈ D.filter (a ∈ ·), β d / d.card
        = ∑ d ∈ D, ∑ _a ∈ d, β d / d.card := by
          refine sum_comm' fun a d => ?_
          simp only [mem_filter]
          exact ⟨fun ⟨_, hd, had⟩ => ⟨had, hd⟩, fun ⟨had, hd⟩ => ⟨(hD d hd).2 had, hd, had⟩⟩
      _ = ∑ d ∈ D, β d := by
          refine sum_congr rfl fun d hd => ?_
          have : (d.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (hD d hd).1).ne'
          rw [sum_const, nsmul_eq_mul]
          field_simp
  have hsub : D ⊆ S.powerset := fun d hd => mem_powerset.2 (hD d hd).2
  rw [← sum_sdiff hsub, add_eq_right] at hsum
  exact (sum_eq_zero_iff_of_nonneg fun e _ => secondWeight_nonneg).1 hsum c
    (mem_sdiff.2 ⟨mem_powerset.2 hc, hcD⟩)

/-- The weights depend continuously on the old ones. -/
theorem continuous_secondWeight : Continuous fun w : α → ℝ => secondWeight S w c := by
  unfold secondWeight
  split_ifs with hc
  · refine continuous_const.mul (continuous_const.max (Continuous.sub ?_ ?_))
    · exact Continuous.finset_inf'_apply hc fun a _ => continuous_apply a
    · unfold outerBound
      induction S \ c using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert b s hb ih =>
        simp only [fold_insert hb]
        exact (continuous_apply b).max ih
  · exact continuous_const

end LowDimensionalTopology.Tower

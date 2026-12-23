/-
The punctures of the glued surface with one prong.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourLone
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPunctures

/-!
# One-pronged punctures of the glued surface

The puncture of a boundary cycle has one prong exactly when one zero is alone on the cycle and
every corner of the cycle where the long sides are not folded back has its short sides folded
back.  The puncture of a marked vertex has one prong exactly when its zero is alone round the
vertex.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Panels.prongs_eq_one_iff`: one prong is two quarters in all.
* `Surface.FatGraph.FatMap.Folding.exists_zero_along`: a zero on every cycle.
* `Surface.FatGraph.FatMap.Folding.prongs_longSpot_eq_one_iff`,
  `Surface.FatGraph.FatMap.Folding.prongs_shortSpot_eq_one_iff`.
-/

noncomputable section

open Set Filter Topology Complex

namespace Surface

namespace Panels

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D] (P : Panels D)

/-- One prong is half a turn at one spot or a quarter turn at each of two. -/
theorem prongs_eq_one_iff (u : P.Spot) : P.prongs u = 1 ↔
    (P.succ u = u ∧ P.quarters u = 2) ∨ (P.succ (P.succ u) = u ∧ P.succ u ≠ u ∧
      P.quarters u = 1 ∧ P.quarters (P.succ u) = 1) := by
  have ht : P.turns u (P.period u) = 2 * P.prongs u := (P.two_mul_prongs u).symm
  have h0 : P.succ^[P.period u] u = u := P.seq_period u
  constructor
  · intro h
    rw [h, mul_one] at ht
    have hle : P.period u ≤ 2 := by
      rw [← ht]
      calc P.period u = ∑ _i ∈ Finset.range (P.period u), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => P.quarters_pos _
    obtain h1 | h2 : P.period u = 1 ∨ P.period u = 2 := by
      have := P.period_pos u
      omega
    · rw [h1] at ht h0
      simp only [turns, seq, Finset.sum_range_one] at ht
      exact Or.inl ⟨h0, by rwa [h0] at ht⟩
    · rw [h2] at ht h0
      simp only [turns, seq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
      rw [show (1 : ℕ) + 1 = 2 from rfl, h0, Function.iterate_one] at ht
      have := P.quarters_pos u
      have := P.quarters_pos (P.succ u)
      refine Or.inr ⟨h0, fun e => ?_, by omega, by omega⟩
      have h1 : P.period u = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 e
      omega
  · rintro (⟨e, hq⟩ | ⟨e, hne, hq, hq'⟩)
    · have h1 : P.period u = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 e
      simp [turns, seq, h1, e, hq] at ht
      omega
    · have h2 : P.period u = 2 :=
        Function.minimalPeriod_eq_prime (p := 2) (hper := e) (hfix := hne)
      simp [turns, seq, h2, Finset.sum_range_succ, e, hq, hq', Function.iterate_succ_apply'] at ht
      omega

end Panels

namespace FatGraph

variable {G : FatGraph}

namespace FatMap

variable {g : FatMap G G}

namespace Folding

open Rectangles

variable (R : g.Folding)

/-- Every boundary cycle has a zero before the end of a dart. -/
theorem exists_zero_along (d : G.Dart) : ∃ a : G.Dart × ℝ, G.nextPerm.SameCycle d a.1 ∧
    a.2 ∈ Ico 0 (R.len a.1) ∧ R.along.height a.1 a.2 = 0 := by
  obtain ⟨z, hz⟩ := R.along.exists_height_eq_zero d
  obtain ⟨n, k, t, -, ht, rfl⟩ := Contour.exists_lift (π := G.nextPerm) R.len_pos d z
  refine ⟨((G.nextPerm ^ n) d, t), ⟨n, by simp⟩, ht, ?_⟩
  rwa [R.along.height_lift] at hz

variable {R}

/-- Short sides have two quarters inside and one at their ends. -/
theorem quarters_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1)) :
    R.shape.quarters (R.shortSpot a) = if a.2 = 0 ∨ a.2 = R.wid a.1 then 1 else 2 := by
  simp only [PanelShape.quarters, shortSpot_val ha, shape]

/-- Long sides have two quarters inside. -/
theorem quarters_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.len a.1)) :
    R.shape.quarters (R.longSpot a) = if a.2 = 0 then 1 else 2 := by
  have hv := longSpot_val (Ico_subset_Icc_self ha)
  split_ifs with h
  · rw [if_pos h] at hv
    simp [PanelShape.quarters, hv, h]
  · rw [if_neg h] at hv
    have := R.wid_pos a.1
    have h1 : ¬ R.wid a.1 + R.len a.1 - a.2 = R.wid a.1 := by linarith [ha.2]
    have h2 : ¬ R.wid a.1 + R.len a.1 - a.2 = 0 := by linarith [ha.2]
    simp [PanelShape.quarters, hv, shape, R.isLength_wid.2, h1, h2]

/-- Different points of long sides, the ends apart, have different spots. -/
theorem eq_of_longSpot_eq {a b : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.len a.1))
    (hb : b.2 ∈ Ico 0 (R.len b.1)) (h : R.longSpot a = R.longSpot b) : a = b := by
  have e := congrArg Subtype.val h
  rw [longSpot_val (Ico_subset_Icc_self ha), longSpot_val (Ico_subset_Icc_self hb)] at e
  split_ifs at e with h1 h2 h3
  · exact e
  · have := congrArg Prod.snd e
    simp only at this
    linarith [R.wid_pos b.1, hb.2]
  · have := congrArg Prod.snd e
    simp only at this
    linarith [R.wid_pos a.1, ha.2]
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have e3 : a.1 = b.1 := by rw [← G.τ_τ a.1, e1, G.τ_τ]
    rw [e3] at e2
    exact Prod.ext e3 (by linarith)

variable (R)

/-- The puncture of a boundary cycle has one prong exactly when its zero is alone and every
corner of the cycle which is no peak of the long sides is one of the short sides. -/
theorem prongs_longSpot_eq_one_iff {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.len a.1))
    (h0 : R.along.height a.1 a.2 = 0) : R.panels.prongs (R.longSpot a) = 1 ↔
      R.along.IsLone a ∧
        ∀ c, G.nextPerm.SameCycle a.1 c → ¬ R.along.IsPeak c → R.cross.IsPeak c := by
  set u := R.longSpot a
  rw [R.panels.prongs_eq_one_iff, R.succ_eq_next, R.succ_eq_next]
  have hq : R.shape.quarters u = if a.2 = 0 then 1 else 2 := quarters_longSpot ha
  have ha' := Ico_subset_Icc_self ha
  have link : R.along.IsLone a → ∀ c, G.nextPerm.SameCycle a.1 c → ¬ R.along.IsPeak c →
      ¬ R.cross.IsPeak c → a = (c, 0) := by
    intro hl c hc h1 h2
    have hz : (0 : ℝ) ∈ Icc 0 (R.len c) := ⟨le_rfl, (R.len_pos c).le⟩
    rcases hl (c, 0) hz (Contour.rel_of_height_eq_zero R.len_pos hc ha' hz h0
      (R.height_link c ⟨h2, h1⟩)) with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e.symm
    · exact absurd e ha.2.ne
    · exact absurd e (R.len_pos c).ne
  constructor
  · rintro (⟨hn, hq2⟩ | ⟨hn, -, hq1, hq1'⟩)
    · have h2 : a.2 ≠ 0 := fun h => by
        have e : R.shape.quarters u = 1 := hq.trans (if_pos h)
        change R.shape.quarters u = 2 at hq2
        omega
      obtain ⟨a', h'⟩ := R.along.exists_isPrev R.len_pos (b := a)
        ⟨lt_of_le_of_ne ha.1 (Ne.symm h2), ha.2.le⟩
      obtain rfl : a' = a :=
        eq_of_longSpot_eq h'.mem.1 ha ((R.next_eq (raysGlued_long h')).symm.trans hn)
      have hl := Contour.isLone_of_isNext R.len_pos h' (Or.inl rfl)
      exact ⟨hl, fun c hc h1 => by_contra fun h3 => h2 (link hl c hc h1 h3 ▸ rfl)⟩
    · obtain ⟨c, t⟩ := a
      obtain rfl : t = 0 := by
        by_contra h
        have e : R.shape.quarters u = 2 := hq.trans (if_neg h)
        change R.shape.quarters u = 1 at hq1
        omega
      have hc : (0 : ℝ) ∈ Icc 0 (R.wid c) := ⟨le_rfl, (R.wid_pos c).le⟩
      have hu : u = R.shortSpot (c, 0) := longSpot_start c
      obtain ⟨⟨e, s⟩, hs⟩ := R.cross.exists_isNext R.wid_pos (a := (c, 0)) ⟨le_rfl, R.wid_pos c⟩
      have hnu : R.next u = R.shortSpot (e, s) := hu ▸ R.next_eq (raysGlued_short hs)
      obtain ⟨hs0, hs1⟩ : 0 < s ∧ s ≤ R.wid e := hs.mem.2
      obtain rfl : s = R.wid e := by
        change R.shape.quarters (R.next u) = 1 at hq1'
        rw [hnu, quarters_shortSpot (a := (e, s)) ⟨hs0.le, hs1⟩] at hq1'
        by_contra h
        simp [hs0.ne', h] at hq1'
      obtain rfl : G.σ e = c :=
        (R.corner_unique c (G.σ e) (R.cross.rel_trans R.wid_pos hc ⟨hs0.le, le_rfl⟩
          ⟨le_rfl, (R.wid_pos _).le⟩ (hs.rel R.wid_pos) (cross_rel_end e))).symm
      have hpk : R.cross.IsPeak (G.σ e) := by
        rcases R.isLocalMax_of_isNext_short hs (Or.inr ⟨rfl, rfl⟩) with h | ⟨hm, hz⟩
        exacts [h, absurd hz (R.corner_ne_zero _ hm)]
      rw [hnu] at hn
      have hlen : R.len (G.τ e) ∈ Ioc 0 (R.len (G.τ e)) := ⟨R.len_pos _, le_rfl⟩
      obtain ⟨a', h'⟩ := R.along.exists_isPrev R.len_pos (b := (G.τ e, R.len (G.τ e))) hlen
      have hn' : R.longSpot a' = u := by
        rw [← R.next_eq (raysGlued_long h'), longSpot_end, G.τ_τ, hn]
      obtain rfl := eq_of_longSpot_eq h'.mem.1 ha hn'
      have hl := Contour.isLone_of_isNext R.len_pos h'
        (Or.inr ⟨rfl, by rw [nextPerm_apply, G.τ_τ]⟩)
      refine ⟨hl, fun c hc h1 => by_contra fun h2 => h2 ?_⟩
      obtain rfl : G.σ e = c := congrArg Prod.fst (link hl c hc h1 h2)
      exact hpk
  · rintro ⟨hl, hcorner⟩
    obtain ⟨b, hb⟩ := R.along.exists_isNext R.len_pos ha
    have hbu : R.next (R.longSpot b) = u := R.next_eq (raysGlued_long hb)
    rcases hl.eq_or_isEnd_of_isNext R.len_pos hb with rfl | ⟨hb1, rfl⟩
    · exact Or.inl ⟨hbu, hq.trans (if_neg hb.mem.2.1.ne')⟩
    · obtain ⟨e, s⟩ := b
      obtain rfl : s = R.len e := hb1
      set c := G.nextPerm e
      have hc : (0 : ℝ) ∈ Ico 0 (R.wid c) := ⟨le_rfl, R.wid_pos c⟩
      have hpk : R.cross.IsPeak c := hcorner c (Equiv.Perm.SameCycle.refl _ _)
        (Contour.not_isLocalMax_of_height_eq_zero R.len_pos h0)
      have hu : u = R.shortSpot (c, 0) := longSpot_start c
      obtain ⟨f, hf⟩ := R.cross.exists_isNext R.wid_pos (a := (c, 0)) hc
      rcases (Contour.isLone_of_isLocalMax R.wid_pos (a := (c, 0)) (Ico_subset_Icc_self hc)
        hpk).eq_or_isEnd_of_isNext R.wid_pos hf with e' | ⟨hf1, hf2⟩
      · exact absurd (congrArg Prod.snd e') hf.mem.2.1.ne'
      obtain rfl : f = (G.τ e, R.wid (G.τ e)) := by
        have : G.σ f.1 = G.σ (G.τ e) := (congrArg Prod.fst hf2).symm.trans (nextPerm_apply e)
        exact Prod.ext (G.σ.injective this) (by rw [hf1, G.σ.injective this])
      have hend : R.longSpot (e, R.len e) = R.shortSpot (G.τ e, R.wid (G.τ e)) := longSpot_end e
      have hnu : R.next u = R.shortSpot (G.τ e, R.wid (G.τ e)) :=
        hu ▸ R.next_eq (raysGlued_short hf)
      have hm : R.wid (G.τ e) ∈ Icc 0 (R.wid (G.τ e)) := ⟨(R.wid_pos _).le, le_rfl⟩
      refine Or.inr ⟨by rw [hnu, ← hend, hbu], fun h => ?_, hq.trans (if_pos rfl), ?_⟩
      · rw [hnu, hu] at h
        have := congrArg Subtype.val h
        rw [shortSpot_val hm, shortSpot_val (Ico_subset_Icc_self hc)] at this
        exact (R.wid_pos _).ne' (congrArg Prod.snd this)
      · change R.shape.quarters _ = 1
        rw [hnu, quarters_shortSpot hm, if_pos (Or.inr rfl)]

/-- The puncture of a marked vertex has one prong exactly when its zero is alone. -/
theorem prongs_shortSpot_eq_one_iff {a : G.Dart × ℝ} (hm : a.1 ∈ G.marked)
    (ha : a.2 ∈ Icc 0 (R.wid a.1)) (h0 : R.cross.height a.1 a.2 = 0) :
    R.panels.prongs (R.shortSpot a) = 1 ↔ R.cross.IsLone a := by
  set u := R.shortSpot a
  rw [R.panels.prongs_eq_one_iff, R.succ_eq_next, R.succ_eq_next]
  have h2 : 0 < a.2 := lt_of_le_of_ne ha.1 fun h => R.corner_ne_zero a.1 hm (h ▸ h0)
  have h3 : a.2 < R.wid a.1 := lt_of_le_of_ne ha.2 fun h => by
    refine R.corner_ne_zero (G.σ a.1) ((sameVertex_σ a.1).mem_marked.1 hm) ?_
    rw [R.cross.height_shift, zero_add, ← h, h0]
  have hq : R.shape.quarters u = 2 := by
    rw [quarters_shortSpot ha, if_neg]
    exact not_or.2 ⟨h2.ne', h3.ne⟩
  obtain ⟨b, hb⟩ := R.cross.exists_isNext R.wid_pos (a := a) ⟨h2.le, h3⟩
  have hnu : R.next u = R.shortSpot b := R.next_eq (raysGlued_short hb)
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, -, hq1, -⟩)
    · have e := congrArg Subtype.val (hnu.symm.trans hn)
      rw [shortSpot_val (Ioc_subset_Icc_self hb.mem.2), shortSpot_val ha] at e
      exact Contour.isLone_of_isNext R.wid_pos hb (Or.inl e)
    · change R.shape.quarters u = 1 at hq1
      omega
  · intro hl
    rcases hl.eq_or_isEnd_of_isNext R.wid_pos hb with rfl | ⟨-, e⟩
    · exact Or.inl ⟨hnu, hq⟩
    · exact absurd (congrArg Prod.snd e) h2.ne'

end Folding

end FatMap

end FatGraph

end Surface

end

import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# An open interval does not cover an open arc twice

The parameter of an open ideal arc is continuous along a continuous curve in the arc, and no
continuous map of an open interval onto an open arc takes each value exactly twice.
-/

noncomputable section

open Set Function
open scoped Manifold Topology

namespace Canon

/-- No continuous map of the unit interval to itself takes each value exactly twice. -/
lemma not_twoToOne {u : ℝ → ℝ} (hc : ContinuousOn u (Ioo 0 1)) (hm : MapsTo u (Ioo 0 1) (Ioo 0 1))
    (h2 : ∀ v ∈ Ioo (0 : ℝ) 1, {x ∈ Ioo (0 : ℝ) 1 | u x = v}.ncard = 2) : False := by
  obtain ⟨s, t, hne, he⟩ := Set.ncard_eq_two.1 (h2 (1 / 2) (by norm_num))
  have hs : s ∈ Ioo (0 : ℝ) 1 ∧ u s = 1 / 2 := he.symm.subset (mem_insert s {t})
  have ht : t ∈ Ioo (0 : ℝ) 1 ∧ u t = 1 / 2 :=
    he.symm.subset (mem_insert_of_mem s (mem_singleton t))
  wlog hst : s < t generalizing s t
  · exact this t s hne.symm (he.trans (pair_comm s t)) ht hs
      (lt_of_le_of_ne (not_lt.1 hst) hne.symm)
  obtain ⟨r, hr⟩ := exists_between hst
  wlog hur : 1 / 2 < u r generalizing u
  · have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.1.trans hr.1, hr.2.trans ht.1.2⟩
    refine this (u := fun x => 1 - u x) (continuousOn_const.sub hc)
      (fun x hx => ⟨by linarith [(hm hx).2], by linarith [(hm hx).1]⟩)
      (fun v hv => ?_) (Eq.trans ?_ he) ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩ ?_
    · rw [← h2 (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩]
      congr 1
      ext x
      simp only [mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    · ext x
      simp only [mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    · have : u r ≠ 1 / 2 := fun h => by
        rcases he.subset (show r ∈ {x ∈ Ioo (0 : ℝ) 1 | u x = 1 / 2} from ⟨hr', h⟩) with e | e <;>
          [exact hr.1.ne' e; exact hr.2.ne e]
      have := lt_of_le_of_ne (not_lt.1 hur) this
      show 1 / 2 < 1 - u r
      linarith
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hs.1.1.trans_le hx.1, hx.2.trans_lt ht.1.2⟩
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hst.le) (hc.mono hsub)
  have hMr : u r ≤ u w := hmax ⟨hr.1.le, hr.2.le⟩
  have hws : s ≠ w := fun e => by rw [← e, hs.2] at hMr; linarith
  have hwt : w ≠ t := fun e => by rw [e, ht.2] at hMr; linarith
  -- values between the level and the maximum are taken on both sides of the maximum only
  have key : ∀ v ∈ Ioo (1 / 2 : ℝ) (u w), ∀ x ∈ Ioo (0 : ℝ) 1, u x = v → x ∈ Icc s t := by
    intro v hv x hx hxv
    obtain ⟨p, hp, hpv⟩ := intermediate_value_Ioo hw.1 (hc.mono (fun z hz => hsub
      ⟨hz.1, hz.2.trans hw.2⟩)) (show v ∈ Ioo (u s) (u w) by rwa [hs.2])
    obtain ⟨q, hq, hqv⟩ := intermediate_value_Ioo' hw.2 (hc.mono (fun z hz => hsub
      ⟨hw.1.trans hz.1, hz.2⟩)) (show v ∈ Ioo (u t) (u w) by rwa [ht.2])
    obtain ⟨a, b, hab, hv2⟩ := Set.ncard_eq_two.1 (h2 v ⟨by linarith [hv.1],
      hv.2.trans (hm (hsub hw)).2⟩)
    have hp' : p ∈ Icc s t := ⟨hp.1.le, hp.2.le.trans hw.2⟩
    have hq' : q ∈ Icc s t := ⟨hw.1.trans hq.1.le, hq.2.le⟩
    have h1 : p ∈ ({a, b} : Set ℝ) := hv2.subset ⟨hsub hp', hpv⟩
    have h2' : q ∈ ({a, b} : Set ℝ) := hv2.subset ⟨hsub hq', hqv⟩
    have hpq : p ≠ q := (hp.2.trans hq.1).ne
    rcases hv2.subset (show x ∈ {x ∈ Ioo (0 : ℝ) 1 | u x = v} from ⟨hx, hxv⟩) with rfl | rfl <;>
      rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl <;>
      first | exact hp' | exact hq' | exact absurd rfl hpq
  -- so the maximum is global
  have hle : ∀ x ∈ Ioo (0 : ℝ) 1, u x ≤ u w := fun x hx => by
    by_contra hgt
    have hxI : x ∉ Icc s t := fun h => hgt (hmax h)
    obtain ⟨v, hv⟩ := exists_between (hur.trans_le hMr)
    rcases lt_or_ge x s with h | h
    · obtain ⟨z, hz, hzv⟩ := intermediate_value_Ioo' h.le (hc.mono fun z hz =>
        ⟨hx.1.trans_le hz.1, hz.2.trans_lt hs.1.2⟩)
        (show v ∈ Ioo (u s) (u x) from ⟨hs.2 ▸ hv.1, hv.2.trans (not_le.1 hgt)⟩)
      exact (hz.2.trans_le (key v hv z ⟨hx.1.trans hz.1, hz.2.trans hs.1.2⟩ hzv).1).false
    · have h' : t < x := not_le.1 fun e => hxI ⟨h, e⟩
      obtain ⟨z, hz, hzv⟩ := intermediate_value_Ioo h'.le (hc.mono fun z hz =>
        ⟨ht.1.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)
        (show v ∈ Ioo (u t) (u x) from ⟨ht.2 ▸ hv.1, hv.2.trans (not_le.1 hgt)⟩)
      exact (hz.1.trans_le' (key v hv z ⟨ht.1.1.trans hz.1, hz.2.trans hx.2⟩ hzv).2).false
  obtain ⟨v, hv⟩ := exists_between (hm (hsub hw)).2
  obtain ⟨a, b, -, he'⟩ := Set.ncard_eq_two.1 (h2 v ⟨by linarith [hv.1, hur], hv.2⟩)
  have ha := he'.symm.subset (mem_insert a _)
  exact absurd (hle a ha.1) (not_le.2 (ha.2 ▸ hv.1))

namespace IdealArc

variable {S : MarkedSurface} (c : IdealArc S)

/-- The parameter of the arc along a curve in the open arc is continuous. -/
lemma continuousOn_invFunOn {g : ℝ → S.carrier} {s : Set ℝ} (hg : ContinuousOn g s)
    (hm : MapsTo g s c.inner) : ContinuousOn (fun x => invFunOn c (Ioo 0 1) (g x)) s := by
  intro x hx
  have hu : ∀ z ∈ s, invFunOn c (Ioo 0 1) (g z) ∈ Ioo (0 : ℝ) 1 ∧
      c (invFunOn c (Ioo 0 1) (g z)) = g z := fun z hz => invFunOn_pos (hm hz)
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  set r := invFunOn c (Ioo 0 1) (g x)
  -- the points of the closed arc with parameters away from `r`
  have hK : IsClosed (c.toFun '' (Icc 0 1 \ Metric.ball r ε)) :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image_of_continuousOn
      (c.continuousOn.mono sdiff_subset)).isClosed
  have hnot : g x ∉ c.toFun '' (Icc 0 1 \ Metric.ball r ε) := by
    rintro ⟨q, ⟨hq, hqr⟩, he⟩
    have hgm : g x ∉ S.marked := by
      rw [← (hu x hx).2]
      exact c.notMem_marked _ (hu x hx).1
    rcases hq.1.eq_or_lt with h | h
    · exact hgm (he ▸ h ▸ c.zero_mem)
    rcases hq.2.eq_or_lt with h' | h'
    · exact hgm (he ▸ h'.symm ▸ c.one_mem)
    · exact hqr (c.injOn ⟨h, h'⟩ (hu x hx).1 (he.trans (hu x hx).2.symm) ▸ Metric.mem_ball_self hε)
  filter_upwards [hg x hx (hK.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin] with z hz hzs
  by_contra hd
  exact hz ⟨_, ⟨Ioo_subset_Icc_self (hu z hzs).1, hd⟩, (hu z hzs).2⟩

/-- An open interval does not map continuously onto an open arc two to one. -/
lemma not_twoToOne_inner {g : ℝ → S.carrier} (hg : ContinuousOn g (Ioo 0 1))
    (hm : MapsTo g (Ioo 0 1) c.inner)
    (h2 : ∀ y ∈ c.inner, {x ∈ Ioo (0 : ℝ) 1 | g x = y}.ncard = 2) : False := by
  have hu : ∀ z ∈ Ioo (0 : ℝ) 1, invFunOn c (Ioo 0 1) (g z) ∈ Ioo (0 : ℝ) 1 ∧
      c (invFunOn c (Ioo 0 1) (g z)) = g z := fun z hz => invFunOn_pos (hm hz)
  refine not_twoToOne (c.continuousOn_invFunOn hg hm) (fun z hz => (hu z hz).1) fun v hv => ?_
  rw [← h2 (c v) (mem_image_of_mem _ hv)]
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hz => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← (hu z hz).2, h]
  · exact c.injOn (hu z hz).1 hv ((hu z hz).2.trans h)

end IdealArc

end Canon

end

/-
The gaps in the lakes of a surface and of its fan.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanMaps

/-!
# Gaps beside a fan

The maps between the gaps of a surface and of its fan respect faces. The nested gaps of the fan
make faces two by two, and across the edges they lead to the gaps of the emptied edge at the vertex.

## Main results

* `PatternedComplex.IsFanEnds.faceSetoid_fanGap`, `faceSetoid_unfanGap`: faces go to faces.
* `PatternedComplex.IsFanEnds.gapSetoid_unfanGap_mateGap`: segments go to segments.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- The gap before a point among the new ones. -/
theorem fanGap_gapBefore (p : Point Q.count) :
    h.fanGap Q (Q.gapBefore p) = (h.fan Q).gapBefore (h.fanPoint Q p) := by
  have hi := p.2.2
  by_cases h₁ : p.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := Q.gapBefore p) h₁
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_mem Q h₁
    refine Place.ext_val (e₁.trans f₁.symm) ?_
    have := congrArg (fanCount U Q.count) f₁
    have := (h.fanLevel_mem Q h₁).2
    have := fanCount_of_free Q (h.prev_free h₁)
    simp only [Pattern.gapBefore, Fin.val_castSucc] at e₂ ⊢
    omega
  by_cases h₂ : C.flip p.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q (x := Q.gapBefore p) h₂
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_flip_mem Q h₂
    exact Place.ext_val (e₁.trans f₁.symm) (e₂.trans f₂.symm)
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (x := Q.gapBefore p) (not_or.2 ⟨h₁, h₂⟩)
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    refine Place.ext_val (e₁.trans f₁.symm) ?_
    have := congrArg (fanLevel U Q.count) f₁
    simp only [Pattern.gapBefore, Fin.val_castSucc] at e₂ ⊢
    omega

/-- The gap after a point among the new ones. -/
theorem fanGap_place (p : Point Q.count) : h.fanGap Q p.place = (h.fanPoint Q p).place := by
  have hi := p.2.2
  by_cases h₁ : p.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := p.place) h₁
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_mem Q h₁
    refine Place.ext_val (e₁.trans f₁.symm) ?_
    have := congrArg (fanCount U Q.count) f₁
    have := (h.fanLevel_mem Q h₁).2
    have := fanCount_of_free Q (h.prev_free h₁)
    simp only [Point.place, Fin.val_succ] at e₂ ⊢
    omega
  by_cases h₂ : C.flip p.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q (x := p.place) h₂
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_flip_mem Q h₂
    refine Place.ext_val (e₁.trans f₁.symm) ?_
    simp only [Point.place, Fin.val_succ] at e₂ ⊢
    omega
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (x := p.place) (not_or.2 ⟨h₁, h₂⟩)
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    refine Place.ext_val (e₁.trans f₁.symm) ?_
    have := congrArg (fanLevel U Q.count) f₁
    simp only [Point.place, Fin.val_succ] at e₂ ⊢
    omega

/-- **Faces go to faces.** -/
theorem faceSetoid_fanGap (x : Place Q.count) :
    (h.fan Q).faceSetoid (h.fanGap Q x) (h.fanGap Q (Q.nextGap x)) := by
  have hi := x.2.2
  by_cases hlt : x.2.1 < Q.count x.1
  · set p : Point Q.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
    have hx : x = Q.gapBefore p := rfl
    rw [show Q.nextGap x = (Q.arc p).place from dif_pos hlt, hx, h.fanGap_gapBefore,
      h.fanGap_place]
    refine Relation.EqvGen.rel _ _ ?_
    rw [Pattern.nextGap, dif_pos (show ((h.fan Q).gapBefore (h.fanPoint Q p)).2.1 <
      (h.fan Q).count ((h.fan Q).gapBefore (h.fanPoint Q p)).1 from (h.fanPoint Q p).2.2)]
    exact congrArg (fun q : Point (h.fan Q).count => q.place) (h.fan_arc_fanPoint Q p).symm
  obtain ⟨z, hz⟩ : ∃ z, Q.nextGap x = z := ⟨_, rfl⟩
  have hz' : z = ⟨C.next x.1, 0⟩ := hz.symm.trans (dif_neg hlt)
  have hz₁ : z.1 = C.next x.1 := congrArg Sigma.fst hz'
  have hz₂ : z.2.1 = 0 := congrArg (fun w : Place Q.count => w.2.1) hz'
  rw [hz]
  by_cases hn : C.next x.1 ∈ U
  · have hp := h.prev_free hn
    rw [Perm.inv_def, Equiv.symm_apply_apply] at hp
    obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q hp
    obtain ⟨f₁, f₂⟩ := h.fanGap_of_mem Q (x := z) (by rwa [hz₁])
    have hzp : C.next⁻¹ z.1 = x.1 := by rw [hz₁, Perm.inv_def, Equiv.symm_apply_apply]
    have := congrArg (fanCount U Q.count) hzp
    have := congrArg Q.count hz₁
    have := fanCount_of_free Q hp
    have := (h.fanLevel_mem Q hn).1
    have := h.fanLevel_next Q x.1
    rw [show h.fanGap Q x = h.fanGap Q z from
      Place.ext_val (e₁.trans (f₁.trans hzp).symm) (by omega)]
  by_cases hf : C.flip x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q hf
    obtain ⟨f₁, f₂⟩ := h.fanGap_of_free Q (x := z) (by rw [hz₁]; exact h.next_free hf)
    have := h.fanLevel_next_of_mem Q hf
    have := congrArg (fanLevel U Q.count) hz₁
    rw [show h.fanGap Q x = h.fanGap Q z from
      Place.ext_val (e₁.trans (f₁.trans hz₁).symm) (by omega)]
  -- a free corner: the old rim crosses the arcs round it
  have hlevel := h.fanLevel_next Q x.1
  have hcount : fanLevel U Q.count (C.flip x.1) ≤ fanCount U Q.count x.1 := by
    by_cases hl : x.1 ∈ U
    · rw [h.fanLevel_eq_zero_of_flip_mem Q (by rwa [C.flip_flip])]
      exact Nat.zero_le _
    · rw [fanCount_of_free Q (not_or.2 ⟨hl, hf⟩)]
      omega
  let y : Place (h.fan Q).count :=
    ⟨x.1, ⟨fanCount U Q.count x.1 - fanLevel U Q.count (C.flip x.1),
      show _ < fanCount U Q.count x.1 + 1 by omega⟩⟩
  have hxy : (h.fan Q).faceSetoid (h.fanGap Q x) y := by
    by_cases hl : x.1 ∈ U
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q hl
      have := fanCount_of_free Q (h.prev_free hl)
      have := (h.fanLevel_mem Q hl).2
      have := congrArg (fanCount U Q.count) e₁
      have : fanCount U Q.count x.1 = 0 := if_pos (Or.inl hl)
      refine faceSetoid_last (P := h.fan Q) (x := h.fanGap Q x) ?_
        (by rw [e₁, next_flip_prev]) (by show _ - _ = 0; omega)
      change _ = fanCount U Q.count _
      omega
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (not_or.2 ⟨hl, hf⟩)
      have := fanCount_of_free Q (not_or.2 ⟨hl, hf⟩)
      rw [show h.fanGap Q x = y from Place.ext_val e₁ (by show _ = _ - _; omega)]
  have hnext : fanLevel U Q.count (C.next x.1) ≤ fanCount U Q.count (C.next x.1) := by
    by_cases hl : C.flip (C.next x.1) ∈ U
    · rw [h.fanLevel_eq_zero_of_flip_mem Q hl]
      exact Nat.zero_le _
    · rw [fanCount_of_free Q (not_or.2 ⟨hn, hl⟩)]
      omega
  let w : Place (h.fan Q).count :=
    ⟨C.next x.1, ⟨fanLevel U Q.count (C.next x.1),
      show _ < fanCount U Q.count (C.next x.1) + 1 by omega⟩⟩
  have hyw : (h.fan Q).faceSetoid y w := Relation.EqvGen.rel _ _
    (h.nextGap_fan_corner Q (z := w) hn (by
      show fanCount U Q.count x.1 ≤
        fanCount U Q.count x.1 - _ + fanLevel U Q.count (C.flip x.1)
      omega) rfl (by
      show fanLevel U Q.count (C.next x.1) +
        (fanCount U Q.count x.1 - fanLevel U Q.count (C.flip x.1)) = fanCount U Q.count x.1
      omega)).symm
  refine Setoid.trans' _ hxy (Setoid.trans' _ hyw ?_)
  by_cases hl : C.flip (C.next x.1) ∈ U
  · obtain ⟨f₁, f₂⟩ := h.fanGap_of_flip_mem Q (x := z) (by rwa [hz₁])
    have := h.fanLevel_eq_zero_of_flip_mem Q hl
    refine faceSetoid_last (P := h.fan Q) (x := w) ?_ (by rw [f₁, hz₁]) (by omega)
    change fanLevel U Q.count (C.next x.1) = fanCount U Q.count (C.next x.1)
    rw [show fanCount U Q.count (C.next x.1) = 0 from if_pos (Or.inr hl)]
    omega
  · obtain ⟨f₁, f₂⟩ := h.fanGap_of_free Q (x := z)
      (by rw [hz₁]; exact not_or.2 ⟨hn, hl⟩)
    have := congrArg (fanLevel U Q.count) hz₁
    rw [show w = h.fanGap Q z from
      Place.ext_val (f₁.trans hz₁).symm (by show fanLevel _ _ _ = _; omega)]

/-- The maps respect faces, back from a gap before a new point. -/
theorem faceSetoid_unfanGap_of_lt {y : Place (h.fan Q).count} (hk : C.kind y.1 = .lake)
    (hy : ¬ h.IsNestedGap Q y) (hlt : y.2.1 < fanCount U Q.count y.1) :
    Q.faceSetoid (h.unfanGap Q y) (h.unfanGap Q ((h.fan Q).nextGap y)) := by
  have hfree : ¬ IsFanLost U y.1 := fun hl => by
    rw [show fanCount U Q.count y.1 = 0 from if_pos hl] at hlt
    omega
  have := fanCount_of_free Q hfree
  rcases h.corner_or_fanPoint Q (⟨y.1, ⟨y.2.1, hlt⟩⟩ : Point (fanCount U Q.count)) with
    hc | ⟨p, hp⟩
  · rcases hc with ⟨hl, hd⟩ | ⟨hh, hd⟩
    · exact absurd (Or.inl ⟨hl, fun hm => hfree (Or.inl hm), hd⟩) hy
    dsimp only at hh hd
    have hle : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1 :=
      not_lt.1 fun hgt => hy (Or.inr ⟨hgt, hd⟩)
    have hn := h.fanLevel_next Q y.1
    have hfree' := h.next_free_of_level Q (d := y.1) (by omega) hd
    have := fanCount_of_free Q hfree'
    have hz : fanCount U Q.count y.1 - y.2.1 < fanCount U Q.count (C.next y.1) + 1 := by omega
    rw [h.nextGap_fan_corner Q (z := ⟨C.next y.1, ⟨_, hz⟩⟩)
      hd hh rfl (by dsimp only; omega)]
    obtain ⟨e₁, e₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) hle
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := ⟨C.next y.1, ⟨_, hz⟩⟩)
      (by dsimp only; omega) (by dsimp only; omega)
    have := congrArg Q.count e₁
    refine faceSetoid_last (by omega) (f₁.trans (congrArg C.next e₁).symm) ?_
    dsimp only at f₂
    omega
  · have hy' : y = h.fanGap Q (Q.gapBefore p) := by
      rw [h.fanGap_gapBefore]
      refine Place.ext_val (congrArg Sigma.fst hp).symm ?_
      exact (congrArg (fun q : Point (fanCount U Q.count) => q.2.1) hp).symm
    have hpk : C.kind p.1 = .lake := by
      rw [← C.kind_eq_of_sameRegion (h.sameRegion_fanPoint Q p), congrArg Sigma.fst hp]
      exact hk
    have hnext : (h.fan Q).nextGap y = h.fanGap Q (Q.arc p).place := by
      rw [hy', h.fanGap_gapBefore, h.fanGap_place, Pattern.nextGap,
        dif_pos (show ((h.fan Q).gapBefore (h.fanPoint Q p)).2.1 <
          (h.fan Q).count ((h.fan Q).gapBefore (h.fanPoint Q p)).1 from (h.fanPoint Q p).2.2)]
      exact congrArg (fun q : Point (h.fan Q).count => q.place) (h.fan_arc_fanPoint Q p)
    rw [hnext, hy']
    refine Setoid.trans' _ (h.faceSetoid_unfanGap_fanGap Q (x := Q.gapBefore p) hpk)
      (Setoid.trans' _ (Relation.EqvGen.rel _ _ ?_) (Setoid.symm' _
        (h.faceSetoid_unfanGap_fanGap Q (x := (Q.arc p).place) ((Q.kind_arc p).trans hpk))))
    rw [Pattern.nextGap,
      dif_pos (show (Q.gapBefore p).2.1 < Q.count (Q.gapBefore p).1 from p.2.2)]
    rfl

/-- The maps respect faces, back from the new gaps off nested faces. -/
theorem faceSetoid_unfanGap {y : Place (h.fan Q).count} (hk : C.kind y.1 = .lake)
    (hy : ¬ h.IsNestedGap Q y) :
    Q.faceSetoid (h.unfanGap Q y) (h.unfanGap Q ((h.fan Q).nextGap y)) := by
  have hi := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hi
  by_cases hlt : y.2.1 < fanCount U Q.count y.1
  · exact h.faceSetoid_unfanGap_of_lt Q hk hy hlt
  obtain ⟨z, hz⟩ : ∃ z, (h.fan Q).nextGap y = z := ⟨_, rfl⟩
  have hz' : z = ⟨C.next y.1, 0⟩ :=
    hz.symm.trans (dif_neg (show ¬ y.2.1 < (h.fan Q).count y.1 from hlt))
  have hz₁ : z.1 = C.next y.1 := congrArg Sigma.fst hz'
  have hz₂ : z.2.1 = 0 := congrArg (fun w : Place (h.fan Q).count => w.2.1) hz'
  have := congrArg (fanLevel U Q.count) hz₁
  have := h.fanLevel_next Q y.1
  have hzp : C.next⁻¹ z.1 = y.1 := by rw [hz₁, Perm.inv_def, Equiv.symm_apply_apply]
  rw [hz]
  by_cases hn : C.next y.1 ∈ U
  · have hp := h.prev_free hn
    rw [Perm.inv_def, Equiv.symm_apply_apply] at hp
    have := fanCount_of_free Q hp
    have := (h.fanLevel_mem Q hn).1
    rcases Nat.eq_zero_or_pos (Q.count (C.next y.1)) with h0 | h0
    · obtain ⟨e₁, e₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) (by omega)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := z) (by omega) (by omega)
      have := congrArg Q.count e₁
      exact faceSetoid_last (by omega) (by rw [f₁, hz₁, e₁]) (by omega)
    · obtain ⟨e₁, e₂⟩ := h.unfanGap_of_head Q (y := y) (by omega) (by omega)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q (y := z) (by omega)
        (by rw [hzp]; exact fun hm => hp (Or.inr hm))
      have := congrArg Q.count (congrArg (fanLake U) hz₁)
      rw [show h.unfanGap Q y = h.unfanGap Q z from
        Place.ext_val (e₁.trans (f₁.trans (congrArg (fanLake U) hz₁)).symm) (by omega)]
  by_cases hf : C.flip y.1 ∈ U
  · have := h.fanLevel_eq_zero_of_flip_mem Q hf
    have : fanCount U Q.count y.1 = 0 := if_pos (Or.inr hf)
    have := h.fanLevel_next_of_mem Q hf
    have := congrArg Q.count hz₁
    obtain ⟨e₁, e₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos (Q.count y.1) with h0 | h0
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := z) (by omega) (by omega)
      have := congrArg Q.count e₁
      exact faceSetoid_last (by omega) (by rw [f₁, hz₁, e₁]) (by omega)
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q (y := z) (by omega) (by rwa [hzp])
      rw [show h.unfanGap Q y = h.unfanGap Q z from
        Place.ext_val (e₁.trans (f₁.trans hzp).symm) (by omega)]
  have hzero : fanLevel U Q.count (C.flip y.1) = 0 := by
    by_cases hl : y.1 ∈ U
    · exact h.fanLevel_eq_zero_of_flip_mem Q (by rwa [C.flip_flip])
    · have := fanCount_of_free Q (not_or.2 ⟨hl, hf⟩)
      by_contra hne
      exact hy (Or.inr ⟨by omega, hn⟩)
  obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := z) (by omega) (by omega)
  suffices he : (h.unfanGap Q y).1 = y.1 ∧ (h.unfanGap Q y).2.1 = Q.count y.1 by
    have := congrArg Q.count he.1
    exact faceSetoid_last (by omega) (by rw [f₁, hz₁, he.1]) (by omega)
  by_cases hl : y.1 ∈ U
  · have := (h.fanLevel_mem Q hl).1
    have : fanCount U Q.count y.1 = 0 := if_pos (Or.inl hl)
    rcases Nat.eq_zero_or_pos (Q.count y.1) with h0 | h0
    · obtain ⟨e₁, e₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) (by omega)
      exact ⟨e₁, by omega⟩
    · obtain ⟨e₁, e₂⟩ := h.unfanGap_of_tail Q (y := y) (by omega)
        fun hm => h.prev_free hl (Or.inr hm)
      have hu := h.fanLake_eq hl hk (Setoid.refl' C.vertexSetoid y.1)
      have := congrArg Q.count hu
      exact ⟨e₁.trans hu, by omega⟩
  · have := fanCount_of_free Q (not_or.2 ⟨hl, hf⟩)
    obtain ⟨e₁, e₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) (by omega)
    exact ⟨e₁, by omega⟩

/-- A nested face has one old gap. -/
theorem unfanGap_nextGap_of_isNestedGap {y : Place (h.fan Q).count} (hy : h.IsNestedGap Q y) :
    h.unfanGap Q ((h.fan Q).nextGap y) = h.unfanGap Q y := by
  rcases hy with ⟨hj, hU, hp⟩ | ⟨hgt, hn⟩
  · obtain ⟨e₁, e₂, e₃⟩ := h.nextGap_nested_tail Q hj hU hp
    have := congrArg (fanLevel U Q.count) e₁
    have := congrArg Q.count e₁
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q (y := (h.fan Q).nextGap y) (by omega) (by omega)
    obtain ⟨g₁, g₂⟩ := h.unfanGap_of_tail Q hj hp
    have hu : fanLake U (C.next ((h.fan Q).nextGap y).1) = fanLake U y.1 := by
      rw [e₁, next_flip_prev]
    have := congrArg Q.count hu
    have := congrArg (fanCount U Q.count) e₁
    exact Place.ext_val (f₁.trans (hu.trans g₁.symm)) (by omega)
  · have hfree := h.free_of_head Q (not_le.2 hgt)
    have := fanCount_of_free Q hfree
    have := h.fanLevel_next Q y.1
    have := y.2.2
    change _ < fanCount U Q.count y.1 + 1 at this
    have hz : fanCount U Q.count y.1 - y.2.1 < fanCount U Q.count (C.next y.1) + 1 := by
      have := fanCount_of_free Q (h.next_free_of_level Q (d := y.1) (by omega) hn)
      omega
    rw [h.nextGap_fan_corner Q (z := ⟨C.next y.1, ⟨_, hz⟩⟩) hn
      (by omega) rfl (by dsimp only; omega)]
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q (y := ⟨C.next y.1, ⟨_, hz⟩⟩)
      (by dsimp only; omega)
      (by rw [Perm.inv_def, Equiv.symm_apply_apply]; exact fun hm => hfree (Or.inr hm))
    obtain ⟨g₁, g₂⟩ := h.unfanGap_of_head Q (y := y) (by omega) (by omega)
    exact Place.ext_val (f₁.trans g₁.symm) (f₂.trans g₂.symm)

/-- The new count on the other dart in the boundary, and the levels there. -/
theorem fanLevel_boundaryMate {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    fanLevel U Q.count (C.boundaryMate d) = fanLevel U Q.count (C.flip d) ∧
      fanLevel U Q.count (C.flip (C.boundaryMate d)) = fanLevel U Q.count d ∧
      fanCount U Q.count (C.boundaryMate d) = fanCount U Q.count d := by
  refine ⟨?_, ?_, (h.fan Q).count_boundaryMate d⟩
  · have := h.fanLevel_congr Q (vertexSetoid_next_boundaryMate (kind_boundaryMate_ne hd))
    rw [boundaryMate_boundaryMate] at this
    rw [this, h.fanLevel_next]
  · rw [← h.fanLevel_next]
    exact (h.fanLevel_congr Q (vertexSetoid_next_boundaryMate hd)).symm

/-- The gaps between old points on one edge are seen alike from its two sides. -/
theorem unfanGap_mateGap_middle {y : Place (h.fan Q).count} (hk : C.kind y.1 ≠ .glued)
    (hfree : ¬ IsFanLost U y.1) (hj : ¬ y.2.1 < fanLevel U Q.count y.1)
    (hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1) :
    h.unfanGap Q ((h.fan Q).mateGap y) = Q.mateGap (h.unfanGap Q y) := by
  obtain ⟨l₁, l₂, l₃⟩ := h.fanLevel_boundaryMate Q hk
  have hc := Q.count_boundaryMate y.1
  have := fanCount_of_free Q hfree
  have e₀ : ((h.fan Q).mateGap y).1 = C.boundaryMate y.1 := rfl
  have e₀' : ((h.fan Q).mateGap y).2.1 = fanCount U Q.count y.1 - y.2.1 := Pattern.val_mateGap _ y
  have := congrArg (fanLevel U Q.count) e₀
  have := congrArg Q.count e₀
  obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q hj hm
  obtain ⟨g₁, g₂⟩ := h.unfanGap_of_middle Q (y := (h.fan Q).mateGap y) (by omega) (by omega)
  refine Place.ext_val (g₁.trans ((Q.fst_mateGap _).trans (congrArg C.boundaryMate f₁)).symm) ?_
  rw [Pattern.val_mateGap]
  have := congrArg Q.count f₁
  omega

/-- **Segments go to segments**, at a tail. -/
theorem gapSetoid_unfanGap_mateGap_tail
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    {y : Place (h.fan Q).count}
    (hk : C.kind y.1 = .lake) (hfree : ¬ IsFanLost U y.1)
    (hj : y.2.1 < fanLevel U Q.count y.1) :
    Q.gapSetoid (h.unfanGap Q y) (h.unfanGap Q ((h.fan Q).mateGap y)) := by
  have hk' : C.kind y.1 ≠ .glued := by rw [hk]; decide
  obtain ⟨l₁, l₂, l₃⟩ := h.fanLevel_boundaryMate Q hk'
  have hc := Q.count_boundaryMate y.1
  have := fanCount_of_free Q hfree
  have e₀ : ((h.fan Q).mateGap y).1 = C.boundaryMate y.1 := rfl
  have e₀' : ((h.fan Q).mateGap y).2.1 = fanCount U Q.count y.1 - y.2.1 := Pattern.val_mateGap _ y
  have := congrArg (fanLevel U Q.count) e₀
  have := congrArg (fanCount U Q.count) e₀
  have := congrArg Q.count e₀
  obtain ⟨g₁, g₂⟩ := h.unfanGap_of_head Q (y := (h.fan Q).mateGap y) (by omega) (by omega)
  obtain ⟨hu, huk, huv, hcu⟩ := h.fanLake_spec Q hlake (d := y.1) (by omega)
  have hsame : fanLake U (C.next ((h.fan Q).mateGap y).1) = fanLake U y.1 :=
    fanLake_congr Q hlake h (Setoid.symm' _ (vertexSetoid_next_boundaryMate hk')) (by omega)
  have := congrArg Q.count hsame
  by_cases hp : C.flip (C.next⁻¹ y.1) ∈ U
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q hj hp
    have hpk : C.kind (C.next⁻¹ y.1) = .lake := by
      rw [← C.kind_next (C.next⁻¹ y.1), ← C.next_apply, next_flip_prev]
      exact hk
    have hmu : C.boundaryMate (C.next⁻¹ y.1) = fanLake U y.1 := by
      have hpk' : C.kind (C.next⁻¹ y.1) ≠ .glued := by rw [hpk]; decide
      have hm := h.boundaryMate_mem hpk' hp
      have hv := vertexSetoid_next_boundaryMate (kind_boundaryMate_ne hpk')
      rw [boundaryMate_boundaryMate, next_flip_prev] at hv
      have hend := h.unique _ hu _ hm (Setoid.trans' _ (Setoid.symm' _ huv) (Setoid.symm' _ hv))
      have hle : C.endSetoid ≤ StateCircles.circleSetoid C.flip C.glue := by
        refine Setoid.eqvGen_le ?_
        rintro a _ ⟨-, rfl⟩
        exact Setoid.trans' _ (StateCircles.circleSetoid_right C.flip C.glue a)
          (StateCircles.circleSetoid_left C.flip C.glue (C.glue a))
      rcases eq_or_eq_boundaryMate (by rw [huk]; decide) (kind_boundaryMate_ne hpk') (hle hend)
        with e | e
      · exact e
      · exact absurd (h.flip_boundaryMate_mem (by rw [huk]; decide) hu)
          (h.flip_notMem (by rwa [← e]))
    refine (Q.gapSetoid_iff_mateGap (by rw [f₁, hpk]; decide)
      (by rw [g₁, hsame, huk]; decide)).2 (Or.inr ?_)
    refine Place.ext_val ((g₁.trans hsame).trans
      ((Q.fst_mateGap _).trans ((congrArg C.boundaryMate f₁).trans hmu)).symm) ?_
    rw [Pattern.val_mateGap]
    have := congrArg Q.count f₁
    have := Q.count_boundaryMate (C.next⁻¹ y.1)
    have := congrArg Q.count hmu
    omega
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q hj hp
    rw [show h.unfanGap Q ((h.fan Q).mateGap y) = h.unfanGap Q y from
      Place.ext_val (g₁.trans (hsame.trans f₁.symm)) (by omega)]

/-- **Segments go to segments**, on a chosen edge. -/
theorem gapSetoid_unfanGap_mateGap_mem {y : Place (h.fan Q).count} (hk : C.kind y.1 = .lake)
    (hsep : C.HasSeparateCaps) (hU : y.1 ∈ U) :
    Q.gapSetoid (h.unfanGap Q y) (h.unfanGap Q ((h.fan Q).mateGap y)) := by
  have hk' : C.kind y.1 ≠ .glued := by rw [hk]; decide
  have hF := h.flip_boundaryMate_mem hk' hU
  have h0 : fanCount U Q.count y.1 = 0 := if_pos (Or.inl hU)
  have hi := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hi
  have e₀ : ((h.fan Q).mateGap y).1 = C.boundaryMate y.1 := rfl
  have e₀' : ((h.fan Q).mateGap y).2.1 = fanCount U Q.count y.1 - y.2.1 := Pattern.val_mateGap _ y
  have hlev := h.fanLevel_eq_zero_of_flip_mem Q hF
  have := congrArg (fanLevel U Q.count) e₀
  have := (h.fanLevel_mem Q hU).1
  obtain ⟨g₁, g₂⟩ := h.unfanGap_of_middle Q (y := (h.fan Q).mateGap y) (by omega) (by omega)
  have hu := h.fanLake_eq hU hk (Setoid.refl' C.vertexSetoid y.1)
  have := congrArg Q.count hu
  obtain ⟨x₁, x₂⟩ : (h.unfanGap Q y).1 = y.1 ∧ (h.unfanGap Q y).2.1 = Q.count y.1 := by
    rcases Nat.eq_zero_or_pos (Q.count y.1) with hc | hc
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := y) (by omega) (by omega)
      exact ⟨f₁, by omega⟩
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q (y := y) (by omega)
        fun hm => h.prev_free hU (Or.inr hm)
      exact ⟨f₁.trans hu, by omega⟩
  refine (Q.gapSetoid_iff_mateGap (by rw [x₁, hk]; decide)
    (by rw [g₁, e₀, hsep _ hk]; decide)).2 (Or.inr ?_)
  refine Place.ext_val ((g₁.trans e₀).trans
    ((Q.fst_mateGap _).trans (congrArg C.boundaryMate x₁)).symm) ?_
  rw [Pattern.val_mateGap]
  have := congrArg Q.count x₁
  omega

/-- **Segments go to segments.** -/
theorem gapSetoid_unfanGap_mateGap (hsep : C.HasSeparateCaps)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    {y : Place (h.fan Q).count}
    (hk : C.kind y.1 = .lake) :
    Q.gapSetoid (h.unfanGap Q y) (h.unfanGap Q ((h.fan Q).mateGap y)) := by
  have hk' : C.kind y.1 ≠ .glued := by rw [hk]; decide
  have e₀ : ((h.fan Q).mateGap y).1 = C.boundaryMate y.1 := rfl
  have hkm : C.kind ((h.fan Q).mateGap y).1 = .lake := hsep _ hk
  have hback := (h.fan Q).mateGap_mateGap y
  by_cases hU : y.1 ∈ U
  · exact h.gapSetoid_unfanGap_mateGap_mem Q hk hsep hU
  by_cases hF : C.flip y.1 ∈ U
  · have := h.gapSetoid_unfanGap_mateGap_mem Q hkm hsep (h.boundaryMate_mem hk' hF)
    rw [hback] at this
    exact Setoid.symm' _ this
  have hfree : ¬ IsFanLost U y.1 := not_or.2 ⟨hU, hF⟩
  by_cases hj : y.2.1 < fanLevel U Q.count y.1
  · exact h.gapSetoid_unfanGap_mateGap_tail Q hlake hk hfree hj
  by_cases hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1
  · have hx : C.kind (h.unfanGap Q y).1 ≠ .glued := by
      rw [(h.unfanGap_of_middle Q hj hm).1]
      exact hk'
    rw [h.unfanGap_mateGap_middle Q hk' hfree hj hm]
    exact (Q.gapSetoid_iff_mateGap hx (kind_boundaryMate_ne hx)).2 (Or.inr rfl)
  obtain ⟨l₁, l₂, l₃⟩ := h.fanLevel_boundaryMate Q hk'
  have := fanCount_of_free Q hfree
  have := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at this
  have e₀' : ((h.fan Q).mateGap y).2.1 = fanCount U Q.count y.1 - y.2.1 := Pattern.val_mateGap _ y
  have := congrArg (fanLevel U Q.count) e₀
  have hfree' : ¬ IsFanLost U ((h.fan Q).mateGap y).1 := by
    rintro (hl | hl)
    · refine hF ?_
      have := h.flip_boundaryMate_mem (by rw [hkm]; decide) hl
      rwa [e₀, boundaryMate_boundaryMate] at this
    · refine hU ?_
      have := h.boundaryMate_mem (by rw [hkm]; decide) hl
      rwa [e₀, boundaryMate_boundaryMate] at this
  have := h.gapSetoid_unfanGap_mateGap_tail Q hlake hkm hfree' (by omega)
  rw [hback] at this
  exact Setoid.symm' _ this

end IsFanEnds

end NormalSurfaces.Knottedness.PatternedComplex

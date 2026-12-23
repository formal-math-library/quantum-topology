/-
The cyclic order of the old points of a fan.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Fan

/-!
# The order of points in a fan

A region has a dart from which every old point moves forward along the rim by one dart at most
when it is pushed into the fan, so old points keep their cyclic order.

## Main results

* `PatternedComplex.IsFanEnds.between_fanPoint_iff`: old points keep their cyclic order.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- A region has a dart that is free at its tail and follows no chosen head. -/
theorem exists_base (d : Fin C.size) :
    ∃ b, C.SameRegion d b ∧ b ∉ U ∧ C.flip (C.next⁻¹ b) ∉ U := by
  have hstep : ∀ b, b ∉ U → C.SameRegion d b →
      ∃ b, C.SameRegion d b ∧ b ∉ U ∧ C.flip (C.next⁻¹ b) ∉ U := fun b hb hdb => by
    by_cases hp : C.flip (C.next⁻¹ b) ∈ U
    · refine ⟨C.next⁻¹ b, hdb.trans ⟨-1, by rw [zpow_neg_one]⟩,
        fun hm => h.flip_notMem hm hp, fun hm => ?_⟩
      have := h.next_free hm
      rw [next_flip_prev] at this
      exact this (Or.inr hp)
    · exact ⟨b, hdb, hb, hp⟩
  by_cases hd : d ∈ U
  · exact hstep _ (fun hm => h.prev_free hd (Or.inl hm)) ⟨-1, by rw [zpow_neg_one]⟩
  · exact hstep d hd (Perm.SameCycle.refl _ _)

/-- Along the rim from such a dart an old point moves one dart at most, and not past it. -/
theorem dartDist_fanPoint {b : Fin C.size} (hb : b ∉ U) (hb' : C.flip (C.next⁻¹ b) ∉ U)
    {p : Point Q.count} (hp : C.SameRegion b p.1) :
    (p.1 ∈ U → dartDist b p.1 = dartDist b (h.fanPoint Q p).1 + 1) ∧
      (C.flip p.1 ∈ U → dartDist b (h.fanPoint Q p).1 = dartDist b p.1 + 1) := by
  obtain ⟨hlt, hp'⟩ := dartDist_spec hp
  constructor <;> intro hU
  · rw [(h.fanPoint_of_mem Q hU).1]
    obtain ⟨k, hk⟩ : ∃ k, dartDist b p.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
      rw [e, iterate_zero_apply] at hp'
      rw [hp'] at hb
      exact hb hU
    rw [hk] at hp' hlt ⊢
    rw [dartDist_eq (k := k) (by omega) ?_]
    rw [← hp', iterate_succ_apply', Perm.inv_def, Equiv.symm_apply_apply]
  · rw [(h.fanPoint_of_flip_mem Q hU).1]
    refine dartDist_eq ?_ (by rw [iterate_succ_apply', hp'])
    refine lt_of_le_of_ne (Nat.succ_le_of_lt hlt) fun e => hb' ?_
    have e' : C.next^[dartDist b p.1 + 1] b = b :=
      (congrArg (fun k => C.next^[k] b) e).trans (iterate_minimalPeriod (f := C.next))
    rw [iterate_succ_apply', hp'] at e'
    rw [← e', Perm.inv_def, Equiv.symm_apply_apply]
    exact hU

/-- Old points keep their order along a rim. -/
theorem rimPos_fanPoint_lt {b : Fin C.size} (hb : b ∉ U) (hb' : C.flip (C.next⁻¹ b) ∉ U)
    {x y : Point Q.count} (hx : C.SameRegion b x.1) (hy : C.SameRegion b y.1)
    (hlt : rimPos b x < rimPos b y) :
    rimPos b (h.fanPoint Q x) < rimPos b (h.fanPoint Q y) := by
  have hx' := hx.trans (h.sameRegion_fanPoint Q x)
  have hy' := hy.trans (h.sameRegion_fanPoint Q y)
  obtain ⟨hkx, hex⟩ := dartDist_spec hx
  obtain ⟨hky, hey⟩ := dartDist_spec hy
  obtain ⟨hkx', hex'⟩ := dartDist_spec hx'
  obtain ⟨hky', hey'⟩ := dartDist_spec hy'
  obtain ⟨hxU, hxF⟩ := h.dartDist_fanPoint Q hb hb' hx
  obtain ⟨hyU, hyF⟩ := h.dartDist_fanPoint Q hb hb' hy
  have hxi := x.2.2
  have hyi := y.2.2
  unfold rimPos at hlt ⊢
  rw [rimOffset_add_lt_iff (by rw [hex]; omega) (by rw [hey]; omega)] at hlt
  rw [rimOffset_add_lt_iff (by rw [hex']; omega) (by rw [hey']; omega)]
  have hxfree := fanCount_of_free Q (not_isFanLost_of_point Q (h.fanPoint Q x))
  rcases hlt with hlt | ⟨heq, hij⟩
  swap
  · have hd : x.1 = y.1 := hex.symm.trans (heq ▸ hey)
    have hsame : (h.fanPoint Q x).1 = (h.fanPoint Q y).1 →
        dartDist b (h.fanPoint Q x).1 = dartDist b (h.fanPoint Q y).1 ∧
        fanCount U Q.count (h.fanPoint Q x).1 = fanCount U Q.count (h.fanPoint Q y).1 ∧
        fanLevel U Q.count (h.fanPoint Q x).1 = fanLevel U Q.count (h.fanPoint Q y).1 :=
      fun e => ⟨congrArg _ e, congrArg _ e, congrArg _ e⟩
    have hcount : Q.count x.1 = Q.count y.1 := congrArg Q.count hd
    by_cases hU : x.1 ∈ U
    · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_mem Q hU
      obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_mem Q (hd ▸ hU)
      obtain ⟨s₁, s₂, -⟩ := hsame (by rw [e₁, f₁, hd])
      omega
    by_cases hF : C.flip x.1 ∈ U
    · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_flip_mem Q hF
      obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_flip_mem Q (hd ▸ hF)
      obtain ⟨s₁, -, -⟩ := hsame (by rw [e₁, f₁, hd])
      omega
    · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨hU, hF⟩)
      obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q (hd ▸ not_or.2 ⟨hU, hF⟩)
      obtain ⟨s₁, -, s₃⟩ := hsame (by rw [e₁, f₁, hd])
      omega
  -- the points are on different darts; their images may be on one
  have hnx : dartDist b y.1 = dartDist b x.1 + 1 → y.1 = C.next x.1 := fun e => by
    rw [← hey, e, iterate_succ_apply', hex]
  have hsame : dartDist b (h.fanPoint Q x).1 = dartDist b (h.fanPoint Q y).1 →
      fanCount U Q.count (h.fanPoint Q x).1 = fanCount U Q.count (h.fanPoint Q y).1 ∧
      fanLevel U Q.count (h.fanPoint Q x).1 = fanLevel U Q.count (h.fanPoint Q y).1 ∧
      fanLevel U Q.count (C.flip (h.fanPoint Q x).1) =
        fanLevel U Q.count (C.flip (h.fanPoint Q y).1) := fun e => by
    have hd : (h.fanPoint Q x).1 = (h.fanPoint Q y).1 := hex'.symm.trans (e ▸ hey')
    exact ⟨congrArg _ hd, congrArg _ hd, congrArg (fun d => fanLevel U Q.count (C.flip d)) hd⟩
  by_cases hU : x.1 ∈ U
  · have := hxU hU
    by_cases hU' : y.1 ∈ U
    · have := hyU hU'
      omega
    by_cases hF' : C.flip y.1 ∈ U
    · have := hyF hF'
      omega
    · have := congrArg (dartDist b) (h.fanPoint_of_free Q (not_or.2 ⟨hU', hF'⟩)).1
      omega
  by_cases hF : C.flip x.1 ∈ U
  · have := hxF hF
    obtain ⟨-, ei, hn⟩ := h.fanPoint_of_flip_mem Q hF
    by_cases hU' : y.1 ∈ U
    · have := hyU hU'
      have : dartDist b y.1 ≠ dartDist b x.1 + 1 := fun e =>
        h.next_free hF (Or.inl (hnx e ▸ hU'))
      obtain ⟨-, f₂, f₃⟩ := h.fanPoint_of_mem Q hU'
      by_cases hk : dartDist b (h.fanPoint Q x).1 = dartDist b (h.fanPoint Q y).1
      · obtain ⟨s₁, s₂, s₃⟩ := hsame hk
        omega
      · omega
    by_cases hF' : C.flip y.1 ∈ U
    · have := hyF hF'
      omega
    · obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨hU', hF'⟩)
      have := congrArg (dartDist b) f₁
      by_cases hk : dartDist b (h.fanPoint Q x).1 = dartDist b (h.fanPoint Q y).1
      · obtain ⟨-, s₂, -⟩ := hsame hk
        omega
      · omega
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_free Q (not_or.2 ⟨hU, hF⟩)
    have := congrArg (dartDist b) e₁
    by_cases hU' : y.1 ∈ U
    · have := hyU hU'
      obtain ⟨-, f₂, f₃⟩ := h.fanPoint_of_mem Q hU'
      by_cases hk : dartDist b (h.fanPoint Q x).1 = dartDist b (h.fanPoint Q y).1
      · obtain ⟨s₁, s₂, s₃⟩ := hsame hk
        omega
      · omega
    by_cases hF' : C.flip y.1 ∈ U
    · have := hyF hF'
      omega
    · have := congrArg (dartDist b) (h.fanPoint_of_free Q (not_or.2 ⟨hU', hF'⟩)).1
      omega

/-- Old points keep their cyclic order. -/
theorem between_fanPoint_iff {p q r : Point Q.count} (hq : C.SameRegion p.1 q.1) :
    Between (h.fanPoint Q p).place (h.fanPoint Q q).place (h.fanPoint Q r).place ↔
      Between p.place q.place r.place := by
  by_cases hr : C.SameRegion p.1 r.1
  swap
  · exact iff_of_false
      (fun e => hr ((h.sameRegion_fanPoint Q p).trans (e.sameRegion.trans
        (h.sameRegion_fanPoint Q r).symm))) fun e => hr e.sameRegion
  obtain ⟨b, hb₀, hb, hb'⟩ := h.exists_base p.1
  have hbp : C.SameRegion b p.1 := hb₀.symm
  have hbq := hbp.trans hq
  have hbr := hbp.trans hr
  have hiff : ∀ {x y : Point Q.count}, C.SameRegion b x.1 → C.SameRegion b y.1 →
      (rimPos b (h.fanPoint Q x) < rimPos b (h.fanPoint Q y) ↔ rimPos b x < rimPos b y) := by
    intro x y hx hy
    refine ⟨fun hlt => ?_, h.rimPos_fanPoint_lt Q hb hb' hx hy⟩
    rcases lt_trichotomy (rimPos b x) (rimPos b y) with h' | h' | h'
    · exact h'
    · have := (rimPlace_rimPos hx).symm.trans (h' ▸ rimPlace_rimPos hy)
      obtain rfl : x = y := Point.ext_val (congrArg (fun z : Place Q.count => z.1) this)
        (by simpa [Point.place] using congrArg (fun z : Place Q.count => z.2.1) this)
      exact absurd hlt (lt_irrefl _)
    · have := h.rimPos_fanPoint_lt Q hb hb' hy hx h'
      omega
  rw [between_place_iff (hbp.trans (h.sameRegion_fanPoint Q p))
    (hbq.trans (h.sameRegion_fanPoint Q q)) (hbr.trans (h.sameRegion_fanPoint Q r)),
    between_place_iff hbp hbq hbr]
  simp only [hiff hbq hbp, hiff hbp hbr, hiff hbr hbq]

end IsFanEnds

end NormalSurfaces.Knottedness.PatternedComplex

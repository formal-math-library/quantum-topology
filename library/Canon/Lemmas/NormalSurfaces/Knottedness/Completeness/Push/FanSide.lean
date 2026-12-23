/-
Colours of a fanned surface carried back to the surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Colours of a fan

A colour of the segments beside a fanned surface gives one beside the surface itself: the gaps
between old points keep their colours and the gaps on an edge that lost its points alternate,
starting from the colour of the emptied edge at the end that was not chosen.

## Main definitions

* `PatternedComplex.IsFanEnds.fanColour`: the colour carried back.

## Main results

* `PatternedComplex.IsFanEnds.isColouring_fanColour`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

/-- The colours along a dart of a lake alternate. -/
theorem Pattern.IsColouring.toNat_apply_mod_two {P : C.Pattern} {col : Place P.count → Bool}
    (hc : P.IsColouring col) {d : Fin C.size} (hd : C.kind d = .lake) (i : Fin (P.count d + 1)) :
    (col ⟨d, i⟩).toNat % 2 = ((col ⟨d, 0⟩).toNat + i.1) % 2 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have := ih (by omega)
    have e := hc.point (⟨d, ⟨i, by omega⟩⟩ : Point P.count) hd
    simp only [Point.place, Pattern.gapBefore, Fin.succ_mk, Fin.castSucc_mk] at e
    rw [e]
    dsimp only at this ⊢
    cases hb : col ⟨d, ⟨i, by omega⟩⟩ <;> simp only [hb] at this ⊢ <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] at this ⊢ <;>
      omega

/-- Two colours of one parity are one. -/
theorem eq_of_toNat_mod_two {a b : Bool} (h : a.toNat % 2 = b.toNat % 2) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The vertex of an end of an edge is one. -/
theorem endSetoid_le_vertexSetoid : C.endSetoid ≤ C.vertexSetoid := by
  refine Setoid.eqvGen_le ?_
  rintro a _ ⟨hk, rfl⟩
  have := vertexSetoid_glue_flip (d := C.glue a) ((C.kind_glue a).trans hk)
  rwa [C.glue_glue] at this

namespace IsFanEnds

variable {U : Finset (Fin C.size)} (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- The other end of a chosen edge has level zero. -/
theorem fanLevel_eq_zero_of_flip_mem {d : Fin C.size} (hd : C.flip d ∈ U) :
    fanLevel U Q.count d = 0 :=
  fanLevel_eq_zero Q fun u hu hdu => h.far _ hd u hu (by rwa [C.flip_flip])

/-- The numbers of the new points at the ends and between them, up to twice a number. -/
theorem fanCount_add_mod_two (d : Fin C.size) :
    (fanCount U Q.count d + fanLevel U Q.count (C.flip d)) % 2 =
      (fanLevel U Q.count d + Q.count d) % 2 := by
  by_cases hd : d ∈ U
  · have h₁ := (h.fanLevel_mem Q hd).1
    have h₂ := h.fanLevel_eq_zero_of_flip_mem Q (d := C.flip d) (by rwa [C.flip_flip])
    have : fanCount U Q.count d = 0 := if_pos (Or.inl hd)
    omega
  by_cases hf : C.flip d ∈ U
  · have h₁ := (h.fanLevel_mem Q hf).1
    have h₂ := h.fanLevel_eq_zero_of_flip_mem Q hf
    have := Q.count_flip d
    have : fanCount U Q.count d = 0 := if_pos (Or.inr hf)
    omega
  · rw [fanCount_of_free Q (not_or.2 ⟨hd, hf⟩)]
    omega

open Classical in
/-- The colour of a fanned surface carried back. -/
noncomputable def fanColour (colT : Place (h.fan Q).count → Bool) (x : Place Q.count) : Bool :=
  if hl : IsFanLost U x.1 then
    decide (((colT ⟨x.1, 0⟩).toNat + fanLevel U Q.count x.1 + x.2.1) % 2 = 1)
  else colT ⟨x.1, ⟨fanLevel U Q.count x.1 + x.2.1, by
    show fanLevel U Q.count x.1 + x.2.1 < fanCount U Q.count x.1 + 1
    rw [fanCount_of_free Q hl]
    omega⟩⟩

variable {colT : Place (h.fan Q).count → Bool}

/-- The colour carried back at a free edge. -/
theorem fanColour_of_free {x : Place Q.count} (hl : ¬ IsFanLost U x.1) {j}
    (hj : j.1 = fanLevel U Q.count x.1 + x.2.1) :
    h.fanColour Q colT x = colT ⟨x.1, j⟩ :=
  (dif_neg hl).trans (congrArg colT (Place.ext_val rfl hj.symm))

/-- Carried back to a lake, the colour alternates from the shifted one. -/
theorem toNat_fanColour_mod_two (hc : (h.fan Q).IsColouring colT) {d : Fin C.size}
    (hd : C.kind d = .lake) (i : Fin (Q.count d + 1)) : (h.fanColour Q colT ⟨d, i⟩).toNat % 2 =
      ((colT ⟨d, 0⟩).toNat + fanLevel U Q.count d + i.1) % 2 := by
  unfold fanColour
  dsimp only
  split_ifs with hl
  · by_cases e : ((colT ⟨d, 0⟩).toNat + fanLevel U Q.count d + i.1) % 2 = 1
    · rw [decide_eq_true e, Bool.toNat_true]
      omega
    · rw [decide_eq_false e, Bool.toNat_false]
      omega
  · rw [hc.toNat_apply_mod_two hd]
    dsimp only
    omega

/-- The colour at a new point is that at the old one. -/
theorem apply_place_fanPoint (hc : (h.fan Q).IsColouring colT) {p : Point Q.count}
    (hp : C.kind p.1 = .lake) :
    colT (h.fanPoint Q p).place = h.fanColour Q colT p.place := by
  refine eq_of_toNat_mod_two ?_
  have hkind := (C.kind_eq_of_sameRegion (h.sameRegion_fanPoint Q p)).trans hp
  refine (hc.toNat_apply_mod_two hkind _).trans ?_
  rw [show h.fanColour Q colT p.place = h.fanColour Q colT ⟨p.1, p.2.succ⟩ from rfl,
    h.toNat_fanColour_mod_two Q hc hp]
  simp only [Fin.val_succ]
  have := p.2.2
  by_cases hU : p.1 ∈ U
  · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_mem Q hU
    have hk : C.kind (C.next⁻¹ p.1) = .lake := by rwa [e₁] at hkind
    have hcorner := hc.corner _ hk
    rw [congrArg (fun d => colT ⟨d, 0⟩) (next_flip_prev p.1)] at hcorner
    have hlast := hc.toNat_apply_mod_two hk (Fin.last _)
    rw [← hcorner] at hlast
    simp only [Fin.val_last] at hlast
    change _ = (_ + fanCount U Q.count (C.next⁻¹ p.1)) % 2 at hlast
    have := (h.fanLevel_mem Q hU).1
    have : (colT ⟨(h.fanPoint Q p).1, 0⟩).toNat = (colT ⟨C.next⁻¹ p.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    have := congrArg (fanCount U Q.count) e₁
    have := Bool.toNat_le (colT ⟨p.1, 0⟩)
    have := Bool.toNat_le (colT ⟨(h.fanPoint Q p).1, 0⟩)
    omega
  by_cases hF : C.flip p.1 ∈ U
  · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_flip_mem Q hF
    have hlast := hc.toNat_apply_mod_two hp (Fin.last _)
    rw [← hc.corner _ hp] at hlast
    simp only [Fin.val_last] at hlast
    change _ = (_ + fanCount U Q.count p.1) % 2 at hlast
    rw [show fanCount U Q.count p.1 = 0 from if_pos (Or.inr hF)] at hlast
    have := h.fanLevel_eq_zero_of_flip_mem Q hF
    have : (colT ⟨(h.fanPoint Q p).1, 0⟩).toNat = (colT ⟨C.next p.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    omega
  · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨hU, hF⟩)
    have : (colT ⟨(h.fanPoint Q p).1, 0⟩).toNat = (colT ⟨p.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    have := congrArg (fanLevel U Q.count) e₁
    omega

/-- The colour carried back is constant on segments, across flips. -/
theorem fanColour_flipGap (hc : (h.fan Q).IsColouring colT) (x : Place Q.count) :
    h.fanColour Q colT (Q.reverseGap C.flip Q.count_flip x) = h.fanColour Q colT x := by
  have hi := x.2.2
  have hcount := Q.count_flip x.1
  unfold fanColour
  split_ifs with h₁ h₂ h₂
  · have hT : colT ⟨C.flip x.1, 0⟩ = colT ⟨x.1, 0⟩ := by
      refine (hc.segment ⟨x.1, 0⟩ _ (Relation.EqvGen.rel _ _ (Or.inl ?_))).symm
      exact Place.ext_val rfl (by
        change 0 = fanCount U Q.count x.1 - 0
        rw [show fanCount U Q.count x.1 = 0 from if_pos h₂])
    refine decide_eq_decide.2 ?_
    change ((colT ⟨C.flip x.1, 0⟩).toNat + fanLevel U Q.count (C.flip x.1) +
      (Q.count x.1 - x.2.1)) % 2 = 1 ↔ _
    rw [hT]
    rcases h₂ with hU | hF
    · have := (h.fanLevel_mem Q hU).1
      have := h.fanLevel_eq_zero_of_flip_mem Q (d := C.flip x.1) (by rwa [C.flip_flip])
      omega
    · have := (h.fanLevel_mem Q hF).1
      have := h.fanLevel_eq_zero_of_flip_mem Q hF
      omega
  · exact absurd ((isFanLost_flip x.1).1 h₁) h₂
  · exact absurd ((isFanLost_flip x.1).2 h₂) h₁
  · refine Eq.symm (hc.segment _ _ ?_)
    refine Relation.EqvGen.rel _ _ (Or.inl (Place.ext_val rfl ?_))
    change fanLevel U Q.count (C.flip x.1) + (Q.count x.1 - x.2.1) =
      fanCount U Q.count x.1 - (fanLevel U Q.count x.1 + x.2.1)
    rw [fanCount_of_free Q h₂]
    omega

/-- The colour carried back is constant on segments, across gluings. -/
theorem fanColour_glueGap (hc : (h.fan Q).IsColouring colT) {x : Place Q.count}
    (hx : C.glue x.1 ≠ x.1) :
    h.fanColour Q colT (Q.reverseGap C.glue Q.count_glue x) = h.fanColour Q colT x := by
  have hi := x.2.2
  have hk : C.kind x.1 = .glued := (C.glue_ne_iff _).1 hx
  have hcount := Q.count_glue x.1
  obtain ⟨hl₁, hl₂⟩ := h.fanLevel_glue Q hk
  unfold fanColour
  split_ifs with h₁ h₂ h₂
  · have hT : colT ⟨C.glue x.1, 0⟩ = colT ⟨x.1, 0⟩ := by
      refine (hc.segment ⟨x.1, 0⟩ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hx, ?_⟩))).symm
      exact Place.ext_val rfl (by
        change 0 = fanCount U Q.count x.1 - 0
        rw [show fanCount U Q.count x.1 = 0 from if_pos h₂])
    refine decide_eq_decide.2 ?_
    change ((colT ⟨C.glue x.1, 0⟩).toNat + fanLevel U Q.count (C.glue x.1) +
      (Q.count x.1 - x.2.1)) % 2 = 1 ↔ _
    rw [hT]
    rcases h₂ with hU | hF
    · have := (h.fanLevel_mem Q hU).1
      have := h.fanLevel_eq_zero_of_flip_mem Q (d := C.flip x.1) (by rwa [C.flip_flip])
      omega
    · have := (h.fanLevel_mem Q hF).1
      have := h.fanLevel_eq_zero_of_flip_mem Q hF
      have := Q.count_flip x.1
      omega
  · exact absurd ((h.isFanLost_glue x.1).1 h₁) h₂
  · exact absurd ((h.isFanLost_glue x.1).2 h₂) h₁
  · refine Eq.symm (hc.segment _ _ ?_)
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨hx, Place.ext_val rfl ?_⟩)
    change fanLevel U Q.count (C.glue x.1) + (Q.count x.1 - x.2.1) =
      fanCount U Q.count x.1 - (fanLevel U Q.count x.1 + x.2.1)
    rw [fanCount_of_free Q h₂, hl₁]
    omega

/-- The colour carried back changes at a point. -/
theorem fanColour_place (hc : (h.fan Q).IsColouring colT) {p : Point Q.count}
    (hp : C.kind p.1 = .lake) :
    h.fanColour Q colT p.place = !h.fanColour Q colT (Q.gapBefore p) := by
  refine eq_of_toNat_mod_two ?_
  have e₁ := h.toNat_fanColour_mod_two Q hc hp p.2.succ
  have e₂ := h.toNat_fanColour_mod_two Q hc hp p.2.castSucc
  simp only [Point.place, Pattern.gapBefore, Fin.val_succ, Fin.val_castSucc] at e₁ e₂ ⊢
  cases hb : h.fanColour Q colT ⟨p.1, p.2.castSucc⟩ <;>
    simp only [hb, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at e₂ ⊢ <;>
    omega

/-- **The colour carried back is a colouring.** -/
theorem isColouring_fanColour (hc : (h.fan Q).IsColouring colT) :
    Q.IsColouring (h.fanColour Q colT) := by
  refine ⟨fun x y hxy => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine Setoid.eqvGen_le (s := Setoid.ker (h.fanColour Q colT)) ?_ hxy
    rintro x y (rfl | ⟨hne, rfl⟩)
    exacts [(h.fanColour_flipGap Q hc x).symm, (h.fanColour_glueGap Q hc hne).symm]
  · refine eq_of_toNat_mod_two ?_
    rw [h.toNat_fanColour_mod_two Q hc hd,
      h.toNat_fanColour_mod_two Q hc (d := C.next d) ((C.kind_next d).trans hd)]
    have hlast := hc.toNat_apply_mod_two hd (Fin.last _)
    rw [← hc.corner d hd] at hlast
    simp only [Fin.val_last, Fin.val_zero] at hlast ⊢
    change _ = (_ + fanCount U Q.count d) % 2 at hlast
    have := h.fanCount_add_mod_two Q d
    have := h.fanLevel_next Q d
    omega
  · exact h.fanColour_place Q hc hp
  · have hk : C.kind (Q.arc p).1 = .lake := (Q.kind_arc p).trans hp
    have hk' : C.kind (h.fanPoint Q p).1 = .lake :=
      (C.kind_eq_of_sameRegion (h.sameRegion_fanPoint Q p)).trans hp
    refine (h.apply_place_fanPoint Q hc hk).symm.trans ?_
    refine (congrArg (fun q : Point (h.fan Q).count => colT q.place)
      (h.fan_arc_fanPoint Q p).symm).trans ?_
    refine (hc.arc (h.fanPoint Q p) hk').trans ?_
    refine Bool.not_inj ?_
    exact (hc.point (h.fanPoint Q p) hk').symm.trans
      ((h.apply_place_fanPoint Q hc hp).trans (h.fanColour_place Q hc hp))

end IsFanEnds

end NormalSurfaces.Knottedness.PatternedComplex

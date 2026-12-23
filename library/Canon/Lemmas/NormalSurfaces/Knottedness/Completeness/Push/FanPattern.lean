/-
The surface pushed over the vertices at chosen ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanOrder

/-!
# The fan of a surface

The arcs between the old points, carried to their new places, and the arcs round the free corners
are disjoint and agree on glued regions: they make a pattern, the surface pushed over the vertices
at the chosen ends.

## Main definitions

* `PatternedComplex.IsFanEnds.fan`: the pushed surface.

## Main results

* `PatternedComplex.IsFanEnds.fan_arc_fanPoint`, `fan_arc_of_isCornerPoint`: its arcs.
* `PatternedComplex.IsFanEnds.gluePoint_fanPoint`: old points seen from glued regions.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)} (h : IsFanEnds U) (Q : C.Pattern)
include h

omit h in
/-- A glued rim runs backwards, from the dart before. -/
theorem glue_prev {d : Fin C.size} (hk : C.kind d = .glued) :
    C.glue (C.next⁻¹ d) = C.next (C.glue d) := by
  have hk' : C.kind (C.next⁻¹ d) = .glued := by
    rw [← hk, ← C.kind_next (C.next⁻¹ d), ← C.next_apply, next_flip_prev]
  have e := C.next_glue_next (C.next⁻¹ d) hk'
  rw [← C.next_apply, ← C.next_apply, next_flip_prev] at e
  exact e.symm

/-- Old points have different places. -/
theorem fanPoint_injective : Injective (h.fanPoint Q) := by
  intro x y e
  have hxy : C.SameRegion x.1 y.1 :=
    (h.sameRegion_fanPoint Q x).trans ((congrArg Sigma.fst e) ▸
      (h.sameRegion_fanPoint Q y).symm)
  obtain ⟨b, hb₀, hb, hb'⟩ := h.exists_base x.1
  have hx : C.SameRegion b x.1 := hb₀.symm
  have hy := hx.trans hxy
  have e' := congrArg (rimPos b) e
  rcases lt_trichotomy (rimPos b x) (rimPos b y) with h' | h' | h'
  · exact absurd e' (h.rimPos_fanPoint_lt Q hb hb' hx hy h').ne
  · have := (rimPlace_rimPos hx).symm.trans (h' ▸ rimPlace_rimPos hy)
    exact Point.ext_val (congrArg (fun z : Place Q.count => z.1) this)
      (by simpa [Point.place] using congrArg (fun z : Place Q.count => z.2.1) this)
  · exact absurd e'.symm (h.rimPos_fanPoint_lt Q hb hb' hy hx h').ne

open Classical in
/-- The other end of a new arc. -/
noncomputable def fanArcFun (q : Point (fanCount U Q.count)) : Point (fanCount U Q.count) :=
  if hq : IsCornerPoint Q q then h.cornerMate Q q
  else h.fanPoint Q (Q.arc (h.exists_fanPoint Q hq).choose)

/-- The arcs between old points are carried along. -/
theorem fanArcFun_fanPoint (p : Point Q.count) :
    h.fanArcFun Q (h.fanPoint Q p) = h.fanPoint Q (Q.arc p) := by
  rw [fanArcFun, dif_neg (h.not_isCornerPoint_fanPoint Q p)]
  exact congrArg (fun z => h.fanPoint Q (Q.arc z))
    (h.fanPoint_injective Q (h.exists_fanPoint Q (h.not_isCornerPoint_fanPoint Q p)).choose_spec)

/-- A point is at a free corner or is an old one. -/
theorem corner_or_fanPoint (q : Point (fanCount U Q.count)) :
    IsCornerPoint Q q ∨ ∃ p, h.fanPoint Q p = q :=
  (em (IsCornerPoint Q q)).imp id (h.exists_fanPoint Q)

/-- An arc has two ends, seen from each other. -/
theorem fanArcFun_fanArcFun (q : Point (fanCount U Q.count)) :
    h.fanArcFun Q (h.fanArcFun Q q) = q := by
  rcases h.corner_or_fanPoint Q q with hq | ⟨p, rfl⟩
  · have e : ∀ {x}, IsCornerPoint Q x → h.fanArcFun Q x = h.cornerMate Q x := fun hx => dif_pos hx
    rw [e hq, e (h.isCornerPoint_cornerMate Q hq), h.cornerMate_cornerMate Q hq]
  · rw [h.fanArcFun_fanPoint, h.fanArcFun_fanPoint, Q.arc_arc]

/-- An arc stays in its region. -/
theorem sameRegion_fanArcFun (q : Point (fanCount U Q.count)) :
    C.SameRegion q.1 (h.fanArcFun Q q).1 := by
  rcases h.corner_or_fanPoint Q q with hq | ⟨p, rfl⟩
  · rw [show h.fanArcFun Q q = h.cornerMate Q q from dif_pos hq]
    exact h.sameRegion_cornerMate Q hq
  · rw [h.fanArcFun_fanPoint]
    exact (h.sameRegion_fanPoint Q p).symm.trans
      ((Q.sameRegion_arc p).trans (h.sameRegion_fanPoint Q (Q.arc p)))

/-- An arc has two different ends. -/
theorem fanArcFun_ne (q : Point (fanCount U Q.count)) : h.fanArcFun Q q ≠ q := by
  rcases h.corner_or_fanPoint Q q with hq | ⟨p, rfl⟩
  · rw [show h.fanArcFun Q q = h.cornerMate Q q from dif_pos hq]
    exact h.cornerMate_ne Q hq
  · rw [h.fanArcFun_fanPoint]
    exact fun e => Q.arc_ne p (h.fanPoint_injective Q e)

/-- The points outside the stretch between a point at a free corner and its mate go in pairs. -/
theorem outside_cornerMate {x : Point (fanCount U Q.count)}
    (hl : x.2.1 < fanLevel U Q.count x.1) (hd : C.flip (C.next⁻¹ x.1) ∉ U)
    {y : Point (fanCount U Q.count)} (hy : C.SameRegion x.1 y.1)
    (hout : rimPos x.1 y < rimPos x.1 x ∨ rimPos x.1 (h.cornerMate Q x) < rimPos x.1 y) :
    rimPos x.1 (h.fanArcFun Q y) < rimPos x.1 x ∨
      rimPos x.1 (h.cornerMate Q x) < rimPos x.1 (h.fanArcFun Q y) := by
  obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
  have hm : C.SameRegion x.1 (h.cornerMate Q x).1 := h.sameRegion_cornerMate Q (Or.inl ⟨hl, hd⟩)
  obtain ⟨hlty, hey⟩ := dartDist_spec hy
  obtain ⟨hltm, hem⟩ := dartDist_spec hm
  set P := minimalPeriod C.next x.1
  have hlast : dartDist x.1 (h.cornerMate Q x).1 = P - 1 := by
    refine dartDist_eq (by have := minimalPeriod_next_pos x.1; omega) ?_
    rw [e₁, eq_comm, Perm.inv_eq_iff_eq]
    refine ((iterate_succ_apply' (⇑C.next) (P - 1) x.1).symm.trans ?_).symm
    rw [show (P - 1).succ = P by have := minimalPeriod_next_pos x.1; omega]
    exact iterate_minimalPeriod
  have hfree := fanCount_of_free Q (not_isFanLost_of_point Q x)
  have hcm := fanCount_of_free Q (not_isFanLost_of_point Q (h.cornerMate Q x))
  have hlevel : fanLevel U Q.count (C.flip (h.cornerMate Q x).1) = fanLevel U Q.count x.1 := by
    rw [e₁, h.fanLevel_prev]
  have hFm : fanCount U Q.count (h.cornerMate Q x).1 = fanCount U Q.count (C.next⁻¹ x.1) :=
    congrArg _ e₁
  have hxlt := x.2.2
  have hylt := y.2.2
  rcases hout with hout | hout
  · -- such a point is nearer the vertex on the same dart
    unfold rimPos at hout
    rw [rimOffset_add_lt_iff (by rw [hey]; omega)
      (by rw [dartDist_self, iterate_zero_apply]; omega),
      dartDist_self] at hout
    rcases hout with hout | ⟨h0, hlt⟩
    · omega
    have hyd : y.1 = x.1 := by rw [← hey, h0, iterate_zero_apply]
    have hyl : y.2.1 < fanLevel U Q.count y.1 := by
      rw [congrArg (fanLevel U Q.count) hyd]
      omega
    have hyd' : C.flip (C.next⁻¹ y.1) ∉ U := by rwa [hyd]
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_tail Q hyl hyd'
    have hd₂ : (h.cornerMate Q y).1 = (h.cornerMate Q x).1 := by rw [f₁, hyd, e₁]
    have hFy : fanCount U Q.count (C.next⁻¹ y.1) = fanCount U Q.count (C.next⁻¹ x.1) := by
      rw [hyd]
    have := (h.cornerMate Q y).2.2
    rw [show h.fanArcFun Q y = h.cornerMate Q y from dif_pos (Or.inl ⟨hyl, hyd'⟩)]
    right
    unfold rimPos
    rw [congrArg (dartDist x.1) hd₂]
    omega
  · -- or it is nearer the vertex on the dart before
    unfold rimPos at hout
    rw [rimOffset_add_lt_iff (by rw [hem]; omega) (by rw [hey]; omega), hlast] at hout
    rcases hout with hout | ⟨h0, hlt⟩
    · omega
    have hyd : y.1 = (h.cornerMate Q x).1 := by rw [← hey, ← h0, ← hlast, hem]
    have hFy : fanCount U Q.count y.1 = fanCount U Q.count (C.next⁻¹ x.1) := by rw [hyd, e₁]
    have hyh : fanCount U Q.count y.1 ≤ y.2.1 + fanLevel U Q.count (C.flip y.1) := by
      rw [congrArg (fun d => fanLevel U Q.count (C.flip d)) hyd, hlevel]
      omega
    have hyd' : C.next y.1 ∉ U := by
      rw [hyd, e₁, next_flip_prev]
      exact fun hm => not_isFanLost_of_point Q x (Or.inl hm)
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_head Q hyh hyd'
    have hd₂ : (h.cornerMate Q y).1 = x.1 := by rw [f₁, hyd, e₁, next_flip_prev]
    rw [show h.fanArcFun Q y = h.cornerMate Q y from dif_pos (Or.inr ⟨hyh, hyd'⟩)]
    left
    unfold rimPos
    rw [congrArg (dartDist x.1) hd₂]
    omega

/-- An arc round a free corner parts no other arc, from a point at a tail. -/
theorem between_cornerMate_tail {x : Point (fanCount U Q.count)}
    (hl : x.2.1 < fanLevel U Q.count x.1) (hd : C.flip (C.next⁻¹ x.1) ∉ U)
    {y : Point (fanCount U Q.count)} (hy : C.SameRegion x.1 y.1)
    (h₁ : y ≠ x) (h₂ : y ≠ h.cornerMate Q x) :
    Between x.place (h.cornerMate Q x).place y.place ↔
      Between x.place (h.cornerMate Q x).place (h.fanArcFun Q y).place := by
  have hx : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
  have hm : C.SameRegion x.1 (h.cornerMate Q x).1 := h.sameRegion_cornerMate Q (Or.inl ⟨hl, hd⟩)
  have hy' := hy.trans (h.sameRegion_fanArcFun Q y)
  have inj : ∀ {u v : Point (fanCount U Q.count)}, C.SameRegion x.1 u.1 → C.SameRegion x.1 v.1 →
      u ≠ v → rimPos x.1 u ≠ rimPos x.1 v := fun hu hv hne e => by
    have := (rimPlace_rimPos hu).symm.trans (e ▸ rimPlace_rimPos hv)
    exact hne (Point.ext_val (congrArg (fun z : Place (fanCount U Q.count) => z.1) this)
      (by simpa [Point.place] using
        congrArg (fun z : Place (fanCount U Q.count) => z.2.1) this))
  have hmate : h.fanArcFun Q x = h.cornerMate Q x := dif_pos (Or.inl ⟨hl, hd⟩)
  have h₃ : h.fanArcFun Q y ≠ x := fun e => h₂ <| by
    rw [← hmate, ← e, h.fanArcFun_fanArcFun]
  have h₄ : h.fanArcFun Q y ≠ h.cornerMate Q x := fun e => h₁ <| by
    rw [← h.fanArcFun_fanArcFun Q y, e, ← hmate, h.fanArcFun_fanArcFun]
  have := inj hy hx h₁
  have := inj hy hm h₂
  have := inj hy' hx h₃
  have := inj hy' hm h₄
  have hlt : rimPos x.1 x < rimPos x.1 (h.cornerMate Q x) := by
    have := x.2.2
    obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
    have := (h.cornerMate Q x).2.2
    obtain ⟨-, hem⟩ := dartDist_spec hm
    unfold rimPos
    rw [rimOffset_add_lt_iff (by rw [dartDist_self, iterate_zero_apply]; omega)
      (by rw [hem]; omega), dartDist_self]
    rcases Nat.eq_zero_or_pos (dartDist x.1 (h.cornerMate Q x).1) with h0 | h0
    · refine Or.inr ⟨h0.symm, ?_⟩
      have hd' : (h.cornerMate Q x).1 = x.1 := by rw [← hem, h0, iterate_zero_apply]
      have := congrArg (fanCount U Q.count) (e₁.symm.trans hd')
      have := h.fanLevel_prev Q x.1
      rw [congrArg C.flip (e₁.symm.trans hd')] at this
      have := fanCount_of_free Q (not_isFanLost_of_point Q x)
      omega
    · exact Or.inl h0
  have fwd := h.outside_cornerMate Q hl hd hy
  have bwd := h.outside_cornerMate Q hl hd hy'
  rw [h.fanArcFun_fanArcFun] at bwd
  rw [between_place_iff hx hm hy, between_place_iff hx hm hy']
  omega

/-- An arc round a free corner parts no other arc. -/
theorem between_cornerMate {x : Point (fanCount U Q.count)} (hq : IsCornerPoint Q x)
    {y : Point (fanCount U Q.count)} (hy : C.SameRegion x.1 y.1)
    (h₁ : y ≠ x) (h₂ : y ≠ h.cornerMate Q x) :
    Between x.place (h.cornerMate Q x).place y.place ↔
      Between x.place (h.cornerMate Q x).place (h.fanArcFun Q y).place := by
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · exact h.between_cornerMate_tail Q hl hd hy h₁ h₂
  obtain ⟨hl', hd'⟩ := h.cornerMate_head_spec Q hh hd
  have hm := h.sameRegion_cornerMate Q (Or.inr ⟨hh, hd⟩)
  have hmm := h.cornerMate_cornerMate Q (Or.inr ⟨hh, hd⟩)
  have key := h.between_cornerMate_tail Q hl' hd' (hm.symm.trans hy) h₂ (by rw [hmm]; exact h₁)
  rw [hmm] at key
  have hmate : h.fanArcFun Q x = h.cornerMate Q x := dif_pos (Or.inr ⟨hh, hd⟩)
  have hne := h.cornerMate_ne Q (Or.inr ⟨hh, hd⟩)
  have h₃ : h.fanArcFun Q y ≠ x := fun e => h₂ <| by
    rw [← hmate, ← e, h.fanArcFun_fanArcFun]
  have h₄ : h.fanArcFun Q y ≠ h.cornerMate Q x := fun e => h₁ <| by
    rw [← h.fanArcFun_fanArcFun Q y, e, ← hmate, h.fanArcFun_fanArcFun]
  rw [between_swap_iff hm.symm (hm.symm.trans hy) hne h₂ h₁,
    between_swap_iff hm.symm (hm.symm.trans (hy.trans (h.sameRegion_fanArcFun Q y))) hne h₄ h₃,
    key]

/-- The new arcs are disjoint. -/
theorem between_fanArcFun (x y : Point (fanCount U Q.count))
    (hb : Between x.place (h.fanArcFun Q x).place y.place) :
    Between x.place (h.fanArcFun Q x).place (h.fanArcFun Q y).place := by
  have hy : C.SameRegion x.1 y.1 := hb.sameRegion
  have hx' := h.sameRegion_fanArcFun Q x
  have hself : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
  have h₁ : y ≠ x := fun e => by
    subst e
    rw [between_place_iff hself hx' hy] at hb
    omega
  have h₂ : y ≠ h.fanArcFun Q x := fun e => by
    subst e
    rw [between_place_iff hself hx' hy] at hb
    omega
  rcases h.corner_or_fanPoint Q x with hxc | ⟨p, rfl⟩
  · rw [show h.fanArcFun Q x = h.cornerMate Q x from dif_pos hxc] at hb h₂ ⊢
    exact (h.between_cornerMate Q hxc hy h₁ h₂).1 hb
  rcases h.corner_or_fanPoint Q y with hyc | ⟨q, rfl⟩
  · -- the arc at the corner does not part the other one, so neither conversely
    have hmate : h.fanArcFun Q y = h.cornerMate Q y := dif_pos hyc
    have h₃ : h.fanArcFun Q y ≠ h.fanPoint Q p := fun e => h₂ <| by
      rw [← e, h.fanArcFun_fanArcFun]
    have h₄ : h.fanArcFun Q y ≠ h.fanArcFun Q (h.fanPoint Q p) := fun e => h₁ <| by
      rw [← h.fanArcFun_fanArcFun Q y, e, h.fanArcFun_fanArcFun]
    have key := h.between_cornerMate Q hyc hy.symm h₁.symm (by rw [← hmate]; exact h₃.symm)
    rw [← hmate] at key
    refine (between_pair_comm (h.sameRegion_fanArcFun Q y) hy.symm (hy.symm.trans hx') h₁.symm
      h₃.symm h₂.symm h₄.symm (h.fanArcFun_ne Q y).symm
      (h.fanArcFun_ne Q (h.fanPoint Q p)).symm key).1 hb
  · rw [h.fanArcFun_fanPoint] at hb ⊢
    rw [h.fanArcFun_fanPoint, h.between_fanPoint_iff Q (Q.sameRegion_arc p)]
    rw [h.between_fanPoint_iff Q (Q.sameRegion_arc p)] at hb
    exact Q.between_arc p q hb

/-- Gluing carries old points to old points. -/
theorem reversePoint_glue_fanPoint (p : Point Q.count) :
    reversePoint C.glue C.glue_glue (h.fanCount_glue Q) (h.fanPoint Q p) =
      h.fanPoint Q (Q.gluePoint p) := by
  have hreg := h.sameRegion_fanPoint Q p
  by_cases hk : C.kind p.1 = .glued
  swap
  · rw [reversePoint_apply_of_eq (C.glue_eq_self
      (by rwa [C.kind_eq_of_sameRegion hreg])), Q.gluePoint_eq_self hk]
  have hk' : C.glue p.1 ≠ p.1 := (C.glue_ne_iff _).2 hk
  have hne : C.glue (h.fanPoint Q p).1 ≠ (h.fanPoint Q p).1 :=
    (C.glue_ne_iff _).2 (by rw [C.kind_eq_of_sameRegion hreg, hk])
  rw [reversePoint_apply_of_ne hne]
  have hg : Q.gluePoint p = ⟨C.glue p.1, ⟨Q.count p.1 - 1 - p.2.1, by
      have := p.2.2; rw [Q.count_glue]; omega⟩⟩ :=
    (reversePoint_apply_of_ne hk' :)
  have hgd : (Q.gluePoint p).1 = C.glue p.1 := congrArg Sigma.fst hg
  have hgi : (Q.gluePoint p).2.1 = Q.count p.1 - 1 - p.2.1 :=
    congrArg (fun z : Point Q.count => z.2.1) hg
  have hcg : Q.count (Q.gluePoint p).1 = Q.count p.1 := by rw [hgd, Q.count_glue]
  have := p.2.2
  have hq' := (h.fanPoint Q p).2.2
  have hfree := fanCount_of_free Q (not_isFanLost_of_point Q (h.fanPoint Q p))
  have hfc := h.fanCount_glue Q (h.fanPoint Q p).1
  obtain ⟨hl₁, hl₂⟩ := h.fanLevel_glue Q
    (show C.kind (h.fanPoint Q p).1 = .glued by rw [C.kind_eq_of_sameRegion hreg, hk])
  by_cases hU : p.1 ∈ U
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_mem Q hU
    have hF : C.flip (Q.gluePoint p).1 ∈ U := by rw [hgd]; exact (h.glue_mem p.1 hk).2 hU
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_flip_mem Q hF
    have hd : C.glue (h.fanPoint Q p).1 = (h.fanPoint Q (Q.gluePoint p)).1 := ?_
    · have := congrArg (fanCount U Q.count) hd
      exact Point.ext_val hd (by simp only; omega)
    show C.glue (h.fanPoint Q p).1 = _
    rw [f₁, hgd, e₁, glue_prev hk]
  by_cases hF : C.flip p.1 ∈ U
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_flip_mem Q hF
    have hU' : (Q.gluePoint p).1 ∈ U := by rw [hgd]; exact (h.glue_mem_iff hk).2 hF
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_mem Q hU'
    have hd : C.glue (h.fanPoint Q p).1 = (h.fanPoint Q (Q.gluePoint p)).1 := by
      rw [f₁, hgd, e₁, next_inv_glue hk]
    have := congrArg (fanCount U Q.count) hd
    exact Point.ext_val hd (by simp only; omega)
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_free Q (not_or.2 ⟨hU, hF⟩)
    have hfree' : ¬ IsFanLost U (Q.gluePoint p).1 := by
      rw [hgd, h.isFanLost_glue]
      exact not_or.2 ⟨hU, hF⟩
    obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q hfree'
    have hd : C.glue (h.fanPoint Q p).1 = (h.fanPoint Q (Q.gluePoint p)).1 := by
      rw [f₁, hgd, e₁]
    have := congrArg (fanLevel U Q.count) hd
    exact Point.ext_val hd (by simp only; omega)

/-- Gluing carries arcs round free corners to such arcs. -/
theorem cornerPoint_reversePoint {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q)
    (hk : C.kind q.1 = .glued) :
    IsCornerPoint Q (reversePoint C.glue C.glue_glue (h.fanCount_glue Q) q) ∧
      h.cornerMate Q (reversePoint C.glue C.glue_glue (h.fanCount_glue Q) q) =
        reversePoint C.glue C.glue_glue (h.fanCount_glue Q) (h.cornerMate Q q) := by
  have hne : C.glue q.1 ≠ q.1 := (C.glue_ne_iff _).2 hk
  have hreg := h.sameRegion_cornerMate Q hq
  have hne' : C.glue (h.cornerMate Q q).1 ≠ (h.cornerMate Q q).1 :=
    (C.glue_ne_iff _).2 (by rw [C.kind_eq_of_sameRegion hreg, hk])
  rw [reversePoint_apply_of_ne hne, reversePoint_apply_of_ne hne']
  obtain ⟨hl₁, hl₂⟩ := h.fanLevel_glue Q hk
  have hFg := h.fanCount_glue Q q.1
  have := q.2.2
  have := fanCount_of_free Q (not_isFanLost_of_point Q q)
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
    set g : Point (fanCount U Q.count) := ⟨C.glue q.1, ⟨fanCount U Q.count q.1 - 1 - q.2.1,
      by rw [h.fanCount_glue]; omega⟩⟩
    have hgh : fanCount U Q.count g.1 ≤ g.2.1 + fanLevel U Q.count (C.flip g.1) := by
      simp only [g]
      omega
    have hk₀ : C.kind (C.next⁻¹ q.1) = .glued := by
      rw [← hk, ← C.kind_next (C.next⁻¹ q.1), ← C.next_apply, next_flip_prev]
    have hgd : C.next g.1 ∉ U := fun hm => hd <| by
      rw [show C.next g.1 = C.glue (C.next⁻¹ q.1) from (glue_prev hk).symm,
        h.glue_mem_iff hk₀] at hm
      exact hm
    refine ⟨Or.inr ⟨hgh, hgd⟩, ?_⟩
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_head Q hgh hgd
    have hd' : (h.cornerMate Q g).1 = C.glue (h.cornerMate Q q).1 := by
      rw [f₁, e₁, glue_prev hk]
    have := congrArg (fanCount U Q.count) e₁
    have := h.fanLevel_prev Q q.1
    have := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hd)
    refine Point.ext_val hd' ?_
    simp only [g] at f₂ ⊢
    omega
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_head Q hh hd
    set g : Point (fanCount U Q.count) := ⟨C.glue q.1, ⟨fanCount U Q.count q.1 - 1 - q.2.1,
      by rw [h.fanCount_glue]; omega⟩⟩
    have hgl : g.2.1 < fanLevel U Q.count g.1 := by
      simp only [g]
      omega
    have hkn : C.kind (C.next q.1) = .glued := by rw [next_apply, C.kind_next, hk]
    have hgd : C.flip (C.next⁻¹ g.1) ∉ U := fun hm => hd <| by
      rw [show C.next⁻¹ g.1 = C.glue (C.next q.1) from next_inv_glue hk, h.glue_mem _ hkn] at hm
      exact hm
    refine ⟨Or.inl ⟨hgl, hgd⟩, ?_⟩
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_tail Q hgl hgd
    have hd' : (h.cornerMate Q g).1 = C.glue (h.cornerMate Q q).1 := by
      rw [f₁, e₁]
      exact next_inv_glue hk
    have hF : fanCount U Q.count (C.next⁻¹ g.1) = fanCount U Q.count (h.cornerMate Q q).1 := by
      rw [show C.next⁻¹ g.1 = C.glue (C.next q.1) from next_inv_glue hk, h.fanCount_glue, e₁]
    have := congrArg (fanCount U Q.count) e₁
    refine Point.ext_val hd' ?_
    simp only [g] at f₂ hF ⊢
    omega

/-- The arcs from both glued regions are the same. -/
theorem fanArcFun_glue (q : Point (fanCount U Q.count)) :
    h.fanArcFun Q (reversePoint C.glue C.glue_glue (h.fanCount_glue Q) q) =
      reversePoint C.glue C.glue_glue (h.fanCount_glue Q) (h.fanArcFun Q q) := by
  rcases h.corner_or_fanPoint Q q with hq | ⟨p, rfl⟩
  · by_cases hk : C.kind q.1 = .glued
    · obtain ⟨hq', e⟩ := h.cornerPoint_reversePoint Q hq hk
      rw [show h.fanArcFun Q q = h.cornerMate Q q from dif_pos hq, ← e]
      exact dif_pos hq'
    · rw [reversePoint_apply_of_eq (C.glue_eq_self hk), reversePoint_apply_of_eq]
      exact C.glue_eq_self (by rwa [C.kind_eq_of_sameRegion (h.sameRegion_fanArcFun Q q)])
  · rw [h.reversePoint_glue_fanPoint, h.fanArcFun_fanPoint, h.fanArcFun_fanPoint,
      h.reversePoint_glue_fanPoint]
    exact congrArg (h.fanPoint Q) (Q.arc_gluePoint p)

/-- **The surface pushed over the vertices at the chosen ends.** -/
noncomputable def fan : C.Pattern where
  count := fanCount U Q.count
  count_flip := fanCount_flip Q
  count_glue := h.fanCount_glue Q
  count_eq_zero_of_cap d hd := by
    by_cases hl : IsFanLost U d
    · exact if_pos hl
    rw [fanCount_of_free Q hl, Q.count_eq_zero_of_cap d hd, fanLevel_eq_zero Q, fanLevel_eq_zero Q]
    · intro u hu hdu
      exact h.not_cap u hu (C.next d) (Setoid.trans' _ (Setoid.symm' _ hdu)
        (vertexSetoid_next d)) (by rw [next_apply, C.kind_next, hd])
    · exact fun u hu hdu => h.not_cap u hu d (Setoid.symm' _ hdu) hd
  arc := Involutive.toPerm (h.fanArcFun Q) (h.fanArcFun_fanArcFun Q)
  arc_arc := h.fanArcFun_fanArcFun Q
  arc_ne := h.fanArcFun_ne Q
  sameRegion_arc := h.sameRegion_fanArcFun Q
  between_arc := h.between_fanArcFun Q
  arc_glue := h.fanArcFun_glue Q

/-- The arcs between old points. -/
theorem fan_arc_fanPoint (p : Point Q.count) :
    (h.fan Q).arc (h.fanPoint Q p) = h.fanPoint Q (Q.arc p) :=
  h.fanArcFun_fanPoint Q p

/-- The arcs round free corners. -/
theorem fan_arc_of_isCornerPoint {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q) :
    (h.fan Q).arc q = h.cornerMate Q q :=
  dif_pos hq

/-- Old points seen from the glued regions. -/
theorem gluePoint_fanPoint (p : Point Q.count) :
    (h.fan Q).gluePoint (h.fanPoint Q p) = h.fanPoint Q (Q.gluePoint p) :=
  h.reversePoint_glue_fanPoint Q p

end NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds

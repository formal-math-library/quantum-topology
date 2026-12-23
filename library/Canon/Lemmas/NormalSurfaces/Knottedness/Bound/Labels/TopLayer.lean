/-
Least labellings when band discs are parallel above or layers of tops.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Decomposition
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.GapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.NoSignedFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.NullClass

/-!
# Least labellings and layers of tops

Suppose that each band disc has parallels above all its points or all points outside it have
parallels above in their stacks. Then either a least labelling has no signed face, or a face is
such a layer of tops. It holds every point below an inward gap, so at these gaps there is no defect.
A face at outward gaps misses the stack beyond its frontier, and the sheets above such faces miss
stacks again, so there is none. Neither is there a null component of the named points, and one of
negative linear cost would be null in a least surface.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.labelDefect_eq_zero_of_ne`.
* `PatternedComplex.Pattern.IsLeastSurface.linearCost_component_nonneg`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s ℓ : Point P.count → Bool}

/-- One of two opposite choices, taken opposite again. -/
private theorem eq_or_eq_not {u t v : Point P.count → Bool} (h₁ : t = u ∨ t = fun q => !u q)
    (h₂ : v = t ∨ v = fun q => !t q) : v = u ∨ v = fun q => !u q := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

/-- The condition on band discs. -/
private abbrev Alternative (P : C.Pattern) (t : Point P.count → Bool) : Prop :=
  ∀ A, P.IsBandDisc t A → (∀ p, A p → P.HasParallelAbove t p) ∨
    ∀ p, ¬ A p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p

/-- The positive face of the flow of the labelling or of the others outside which all points have
parallels above in their stacks. -/
private def IsTopFace (P : C.Pattern) (t ℓ : Point P.count → Bool) (p₀ : Point P.count) : Prop :=
  ∃ m, (m = ℓ ∨ m = fun q => !ℓ q) ∧ P.IsLabelFace t m p₀ ∧
    (∀ q, P.InLabelFace t m p₀ q → 0 ≤ P.labelFlow t m q) ∧
    ∀ q, ¬ P.InLabelFace t ℓ p₀ q → P.HasParallelAbove t q ∧ t (P.upperMate t q) = t q

/-- No signed face, or a layer of tops. -/
private theorem not_isLabelFace_or_exists (h : P.IsLeastLabelling ℓ) (hs : P.IsCoorientation s)
    (hN : P.IsNormal) (hd : ∀ t, (t = s ∨ t = fun q => !s q) → P.HasGapDiscs t)
    (halt : ∀ t, (t = s ∨ t = fun q => !s q) → Alternative P t) :
    (∀ t, (t = s ∨ t = fun q => !s q) → ∀ p, ¬ P.IsLabelFace t ℓ p) ∨
      ∃ t p, (t = s ∨ t = fun q => !s q) ∧ IsTopFace P t ℓ p := by
  classical
  have hcoor : ∀ {t}, (t = s ∨ t = fun q => !s q) → P.IsCoorientation t := by
    rintro t (rfl | rfl)
    exacts [hs, hs.not]
  by_cases hall : ∀ t m p, (t = s ∨ t = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      P.IsLabelFace t m p → (∀ q, P.InLabelFace t m p q → 0 ≤ P.labelFlow t m q) →
      ∀ q, P.InLabelFace t m p q → P.HasParallelAbove t q
  · refine Or.inl fun t ht p hf => h.not_isLabelFace (hcoor ht) hN (hd t ht)
      (hd _ (eq_or_eq_not ht (.inr rfl))) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun u m q hu hm hfq hq _ => hall u m q (eq_or_eq_not ht hu) hm hfq hq)
      (fun _ _ _ _ _ _ _ _ _ => trivial) p trivial hf
  · push Not at hall
    obtain ⟨t, m, p, ht, hm, hf, hpos, q, hq, hnot⟩ := hall
    have hl : P.IsLabelling m := by
      rcases hm with rfl | rfl
      exacts [h.toIsLabelling, h.toIsLabelling.not]
    refine Or.inr ⟨t, p, ht, m, hm, hf, hpos, fun r hr => ?_⟩
    refine ((halt t ht _ (hl.isBandDisc hN.isArcSystem (hcoor ht) (hd t ht) hf hpos)).resolve_left
      fun hpar => hnot (hpar q hq)) r fun hr' => hr ?_
    rcases hm with rfl | rfl
    exacts [hr', inLabelFace_not.1 hr']

/-- A point below an inward gap has nothing above it in its stack. -/
private theorem not_isStackStep_upperGap {p : Point P.count}
    (h : P.IsInwardGap s (P.upperGap s p)) (q : Point P.count) : ¬ P.IsStackStep s p q := fun e =>
  not_isStackStep_of_isInwardGap (s := fun r => !s r)
    (by simpa only [lowerGap, Bool.not_not] using h) q (isStackStep_not.2 e)

/-- **Beside a layer of tops there is no defect at inward gaps.** -/
private theorem labelDefect_eq_zero_upperGap (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) {p₀ : Point P.count} (htop : IsTopFace P s ℓ p₀)
    {p : Point P.count} (hk : C.kind p.1 = .glued) (hin : P.IsInwardGap s (P.upperGap s p)) :
    P.labelDefect ℓ (P.upperGap s p) = 0 := by
  obtain ⟨m, hm, -, hpos, hA1⟩ := htop
  have hl : P.IsLabelling m := by
    rcases hm with rfl | rfl
    exacts [h, h.not]
  have hmem : ∀ q, P.IsInwardGap s (P.upperGap s q) → P.InLabelFace s m p₀ q := fun q hq => by
    have hq' : P.InLabelFace s ℓ p₀ q := by
      by_contra hn
      obtain ⟨hpar, he⟩ := hA1 q hn
      exact not_isStackStep_upperGap hq _ (hpar.isStackStep he)
    rcases hm with rfl | rfl
    exacts [hq', inLabelFace_not.2 hq']
  have hg : P.IsInwardGap s (P.upperGap s (P.gluePoint p)) := by
    rw [upperGap_gluePoint hs hk]
    exact hin.glueGap hs (by rw [fst_upperGap, hk])
  have h0 := (hl.inLabelFace_gluePoint_iff hA hs hpos (hmem p hin)).1 (hmem _ hg)
  rw [labelFlow, if_pos hk] at h0
  rcases hm with rfl | rfl
  · revert h0
    cases s p <;> simp [sideSign]
  · revert h0
    cases s p <;> simp [sideSign, labelDefect_not]

/-- **Beside a layer of tops there is no defect at changes of sign.** -/
private theorem labelDefect_eq_zero_beside (h : P.IsLeastLabelling ℓ) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hd : ∀ t, (t = s ∨ t = fun q => !s q) → P.HasGapDiscs t)
    (hK : ∀ x₀ (ht : P.IsCoorientation fun q => !s q)
      (hx₀ : P.IsInwardGap (fun q => !s q) x₀),
        2 * ((lakeSegmentCount ht hx₀ : ℤ) - lakeStripCount ht hx₀) + markedSegmentCount ht hx₀ <
          4 * gapEuler ht hx₀)
    (halt : ∀ t, (t = s ∨ t = fun q => !s q) → Alternative P t)
    {p₀ : Point P.count} (htop : IsTopFace P s ℓ p₀) {p q : Point P.count}
    (hk : C.kind p.1 = .glued) (hpq : P.gapBefore q = p.place) (hne : s q ≠ s p) :
    P.labelDefect ℓ p.place = 0 := by
  classical
  have hA := hN.isArcSystem
  cases hsp : s p
  swap
  · rw [← upperGap_of_up hsp]
    refine labelDefect_eq_zero_upperGap h.toIsLabelling hA hs htop hk ?_
    rw [upperGap_of_up hsp]
    exact ⟨p, q, rfl, hpq, hsp, by cases hq : s q <;> simp_all⟩
  refine h.toIsLabelling.labelDefect_eq_zero_of_inward hA hs.not hconn
    (fun x₀ hx₀ => hK x₀ hs.not hx₀) (fun p₁ hin hf => ?_) (x := p.place)
    ⟨p, q, rfl, hpq, by simp [hsp], by cases hq : s q <;> simp_all⟩ hk
  let Φ : (Point P.count → Prop) → Prop := P.MissesStack s
  have hcoor : ∀ {t}, (t = s ∨ t = fun q => !s q) → P.IsCoorientation t := by
    rintro t (rfl | rfl)
    exacts [hs, hs.not]
  have hlab : ∀ {m}, (m = ℓ ∨ m = fun q => !ℓ q) → P.IsLabelling m := by
    rintro m (rfl | rfl)
    exacts [h.toIsLabelling, h.toIsLabelling.not]
  have hbottom : ∀ a, P.IsInwardGap (fun r => !s r) (P.upperGap (fun r => !s r) a) →
      ∀ b, ¬ P.IsStackStep s b a := fun a ha => not_isStackStep_of_isInwardGap ha
  -- such a face misses the stack beyond its frontier
  have hΦ : Φ (P.InLabelFace (fun r => !s r) ℓ p₁) := by
    obtain ⟨m, hm, hfm, hpos, -⟩ := IsLabelFace.exists_nonneg hf
    obtain ⟨x, hx, hxne⟩ := hfm.exists_ne
    have hkx : C.kind x.1 = .glued := by_contra fun e => hxne (labelFlow_eq_zero e)
    have hset : ∀ r, P.InLabelFace (fun r => !s r) m p₁ r ↔
        P.InLabelFace (fun r => !s r) ℓ p₁ r := fun r => by
      rcases hm with rfl | rfl
      exacts [Iff.rfl, inLabelFace_not]
    refine ⟨P.gluePoint x, fun y hy hyF => hxne ?_⟩
    have hgx : P.IsInwardGap (fun r => !s r) (P.upperGap (fun r => !s r) (P.gluePoint x)) := by
      rw [upperGap_gluePoint hs.not hkx]
      exact (hin x ((hset x).1 hx)).glueGap hs.not (by rw [fst_upperGap, hkx])
    have e := eq_of_bottom (hbottom _ hgx) (hbottom _ (hin y hyF)) hy
    exact ((hlab hm).inLabelFace_gluePoint_iff hA hs.not hpos hx).1 (e ▸ (hset y).2 hyF)
  have hside : ∀ {t}, (t = (fun r => !s r) ∨ t = fun r => !(fun r => !s r) r) →
      (t = s ∨ t = fun r => !s r) := fun ht => eq_or_eq_not (.inr rfl) ht
  refine h.not_isLabelFace hs.not hN (hd _ (.inr rfl)) (hd _ (hside (.inr rfl))) Φ
    (fun A B hAB hB => hB.mono hAB) (fun t m a ht hm hfa hpos hΦa => ?_)
    (fun t m a ht hm hfa hpos hΦa hpar => ?_) p₁ hΦ hf
  · refine (halt t (hside ht) _ ((hlab hm).isBandDisc hA (hcoor (hside ht))
      (hd t (hside ht)) hfa hpos)).resolve_right fun hA1 => not_missesStack hA1 ?_
    rcases hside ht with rfl | rfl
    exacts [hΦa, missesStack_not.2 hΦa]
  · -- the sheet above misses a stack
    obtain ⟨t', ht', he, -⟩ := (hlab hm).exists_isLayer_upperMate (hcoor (hside ht)) hN hpar
    rcases ht' with rfl | rfl
    · obtain ⟨x, hx⟩ := hΦa
      refine ⟨x, fun y hy => ?_⟩
      rintro ⟨b, hb, rfl⟩
      have hst : Relation.EqvGen (P.IsStackStep s) b (P.upperMate t' b) := by
        have := Relation.EqvGen.rel _ _ ((hpar b hb).isStackStep (he b hb))
        rcases hside ht with rfl | rfl
        exacts [this, eqvGen_isStackStep_not.1 this]
      exact hx b (.trans _ _ _ hy (.symm _ _ hst)) hb
    have hopp : ∀ b, P.InLabelFace t m a b → t (P.upperMate t b) = !t b := fun b hb => by
      rw [← he b hb, Bool.not_not]
    obtain ⟨x, hx, hxne⟩ := hfa.exists_ne
    have hkx : C.kind x.1 = .glued := by_contra fun e => hxne (labelFlow_eq_zero e)
    have hxin := (hpar x hx).isInwardGap (hopp x hx)
    rcases hside ht with rfl | rfl
    · refine absurd ?_ hxne
      have h0 := labelDefect_eq_zero_upperGap h.toIsLabelling hA hs htop hkx hxin
      rcases hm with rfl | rfl <;> simp [labelFlow, hkx, h0, labelDefect_not]
    refine ⟨x, fun y hy => ?_⟩
    rintro ⟨b, hb, rfl⟩
    have heq : P.upperGap (fun r => !s r) (P.upperMate (fun r => !s r) b) =
        P.upperGap (fun r => !s r) b := by
      have := ((hpar b hb).upperGap_upperMate
        (s' := fun q => !(fun r => !s r) q) (he b hb)).1
      simpa only [Bool.not_not] using this
    have hbin := (hpar b hb).isInwardGap (hopp b hb)
    have hxy := eq_of_bottom (hbottom _ hxin) (hbottom _ (heq ▸ hbin)) hy
    have hkb : C.kind b.1 = .glued := by
      rw [← (hpar b hb).upperMate.1, ← hxy]
      exact hkx
    have h₁ := hpos x hx
    have h₂ := hpos b hb
    simp only [labelFlow, if_pos hkx, if_pos hkb] at h₁ h₂ hxne
    have hob : (!s (P.upperMate (fun r => !s r) b)) = !(!s b) := hopp b hb
    rw [hxy, heq, hob, sideSign_not] at h₁ hxne
    exact hxne (by linarith)

variable {hA : IsArcSystem P.arc}

/-- **A least surface has no defect at changes of sign**, for a least labelling, when its band
discs are parallel above or layers of tops. -/
theorem IsLeastSurface.labelDefect_eq_zero_of_ne (h : P.IsLeastSurface) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) (hn : ¬ C.IsNull (P.signedCount s))
    (hK : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ (ht : P.IsCoorientation t) x₀
      (hx₀ : P.IsInwardGap t x₀),
        2 * ((lakeSegmentCount ht hx₀ : ℤ) - lakeStripCount ht hx₀) + markedSegmentCount ht hx₀ <
          4 * gapEuler ht hx₀)
    (halt : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ A, P.IsBandDisc t A →
      (∀ p, A p → P.HasParallelAbove t p) ∨
        ∀ p, ¬ A p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p)
    (hℓ : P.IsLeastLabelling ℓ) {p q : Point P.count} (hk : C.kind p.1 = .glued)
    (hpq : P.gapBefore q = p.place) (hne : s q ≠ s p) : P.labelDefect ℓ p.place = 0 := by
  have hd : ∀ t, (t = s ∨ t = fun q => !s q) → P.HasGapDiscs t := fun t ht =>
    hasGapDiscs_of_lt hN.isArcSystem h.isConnected (by
      rcases ht with rfl | rfl
      · exact hn
      · exact fun e => hn (by simpa [signedCount_not] using e.neg))
      fun x₀ hs' hx₀ => hK t ht hs' x₀ hx₀
  rcases not_isLabelFace_or_exists hℓ hs hN hd halt with hno | ⟨t, p₀, ht, htop⟩
  · exact hℓ.toIsLabelling.labelDefect_eq_zero_of_ne hN.isArcSystem hs h.isConnected hK hno hk
      hpq hne
  · have hsub : ∀ u, (u = t ∨ u = fun q => !t q) → (u = s ∨ u = fun q => !s q) := fun u hu =>
      eq_or_eq_not ht hu
    have htc : P.IsCoorientation t := by
      rcases ht with rfl | rfl
      exacts [hs, hs.not]
    refine labelDefect_eq_zero_beside hℓ hN htc h.isConnected (fun u hu => hd u (hsub u hu))
      (fun x₀ ht' hx₀ => hK _ (hsub _ (.inr rfl)) ht' x₀ hx₀)
      (fun u hu => halt u (hsub u hu)) htop hk hpq ?_
    rcases ht with rfl | rfl
    · exact hne
    · simpa using hne

/-- **A component of the named points of a least labelling has no negative linear cost**, when
the band discs of the least surface are parallel above or layers of tops. -/
theorem IsLeastSurface.linearCost_component_nonneg (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    (hN : P.IsNormal) (hs : P.IsCoorientation s) (hn : ¬ C.IsNull (P.signedCount s))
    (hK : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ (ht : P.IsCoorientation t) x₀
      (hx₀ : P.IsInwardGap t x₀),
        2 * ((lakeSegmentCount ht hx₀ : ℤ) - lakeStripCount ht hx₀) + markedSegmentCount ht hx₀ <
          4 * gapEuler ht hx₀)
    (halt : ∀ t, (t = s ∨ t = fun q => !s q) → ∀ A, P.IsBandDisc t A →
      (∀ p, A p → P.HasParallelAbove t p) ∨
        ∀ p, ¬ A p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p)
    (hℓ : P.IsLeastLabelling ℓ) (hw : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ))
    (u : Point (Carrier.blow hw).count) :
    0 ≤ (part ((Carrier.blow hw).isPartition_component u)).linearCost := by
  by_contra hneg
  have hzero := fun p q => h.labelDefect_eq_zero_of_ne hN hs hn hK halt hℓ (p := p) (q := q)
  have hd : ∀ t, (t = s ∨ t = fun q => !s q) → P.HasGapDiscs t := fun t ht =>
    hasGapDiscs_of_lt hN.isArcSystem h.isConnected (by
      rcases ht with rfl | rfl
      · exact hn
      · exact fun e => hn (by simpa [signedCount_not] using e.neg))
      fun x₀ hs' hx₀ => hK t ht hs' x₀ hx₀
  have hbal : ∀ {t : Point P.count → Bool}, (t = s ∨ t = fun q => !s q) → ∀ p q : Point P.count,
      C.kind p.1 = .glued → P.gapBefore q = p.place → t q ≠ t p →
        P.copiesOn (P.labelWeight ℓ) p.1 - P.copiesBelow (P.labelWeight ℓ) p.place -
          P.copiesBelow (P.labelWeight ℓ) (P.glueGap p.place) = 0 := by
    intro t ht p q hk hpq hne
    have e : P.labelDefect ℓ p.place = 0 := hzero p q hk hpq (by
      rcases ht with rfl | rfl
      · exact hne
      · simpa using hne)
    simp only [labelDefect, Point.place] at e ⊢
    omega
  rcases not_isLabelFace_or_exists hℓ hs hN hd halt with hno | ⟨t, p₀, ht, htop⟩
  · obtain ⟨p, hp | hp⟩ := hℓ.toIsLabelling.exists_isLabelFace_of_linearCost_neg hs h.isConnected
      (h.linearCost_nonneg hG) hw (isCoorientation_blow_of_balanced hs hw (hbal (.inl rfl)))
      (not_le.1 hneg)
    · exact hno s (.inl rfl) p hp
    · exact hno _ (.inr rfl) p hp
  obtain ⟨m, hm, hf, hpos, hA1⟩ := htop
  have htc : P.IsCoorientation t := by
    rcases ht with rfl | rfl
    exacts [hs, hs.not]
  have hσ : (Carrier.blow hw).IsCoorientation (t ∘ namedPoint hw) :=
    isCoorientation_blow_of_balanced htc hw (hbal ht)
  have hout : ∃ r, ¬ P.InLabelFace t ℓ p₀ r := by
    obtain ⟨x, hx, hxne⟩ := hf.exists_ne
    have hm' : P.IsLabelling m := by
      rcases hm with rfl | rfl
      exacts [hℓ.toIsLabelling, hℓ.toIsLabelling.not]
    refine ⟨P.gluePoint x, fun e => hxne ?_⟩
    refine (hm'.inLabelFace_gluePoint_iff hN.isArcSystem htc hpos hx).1 ?_
    rcases hm with rfl | rfl
    exacts [e, inLabelFace_not.2 e]
  have hnull := hℓ.toIsLabelling.not_isNull_component hN htc h.isConnected (fun p q hk hpq hne => by
    have := hbal ht p q hk hpq hne
    simp only [labelDefect, Point.place] at this ⊢
    omega) hA1 hout hσ u
  -- a component of non-zero class would be less than the least surface
  have hk := (Carrier.blow hw).isPartition_component u
  have hcQ := cost_eq_linearCost_add hG ((Carrier.blow hw).isConnected_component u)
    (hσ.part hk) hnull
  obtain ⟨s₀, hs₀, hn₀⟩ := h.1
  have hcP := cost_eq_linearCost_add hG h.isConnected hs₀ hn₀
  have := h.linearCost_nonneg hG
  exact absurd (h.2 _ _ (hσ.part hk) hnull) (not_le.2 (rank_lt_of_cost_lt (by omega)))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

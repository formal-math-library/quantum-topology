/-
The chain of a group inside the parallelity bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafNodes

/-!
# The regions at the chain of a group inside the bundle

The regions of such a chain lie between parallel discs and are glued to regions of the core. With
all ports of the group among them, the cells of the group are closed once the chain is unglued, and
away from the ports nothing changes.

## Main definitions

* `IsGroupChain`: the hypotheses on the chain.

## Main results

* `IsGroupChain.inCore_glue_of_mem_chainDarts`: off the core the chain is glued into the core.
* `IsGroupChain.glue_mem`: the cells of the group are closed when the chain is unglued.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset CompressedPattern StateCircles

variable {C : PatternedComplex} (P : C.Pattern)

/-- The regions of a chain are of cells between parallel discs, glued to the core, and all ports
of the group are among them. -/
structure IsGroupChain (m : CompressedPattern) (s : Finset (Place P.count))
    (out : List (Fin (C.cut P).size)) : Prop where
  /-- The regions are glued and four-sided. -/
  quad : ∀ o ∈ out, (C.cut P).kind o = .glued ∧
    (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next o))) = o
  /-- They are outside the core. -/
  outside : ∀ o ∈ out, m.inCore (P.cutCode o) = false
  /-- They are glued into the core. -/
  into : ∀ o ∈ out, m.inCore (P.cutCode ((C.cut P).glue o)) = true
  /-- The set of gaps is closed. -/
  closed : P.IsBundleClosed s
  /-- The ports of the group are among them. -/
  port : ∀ x ∈ s, gapPair x ∈ m.portGaps →
    cutEquiv P (.seg x) ∈ (C.cut P).chainDarts out

variable {P}

/-- The gap before a glued point is the glued gap. -/
theorem gapBefore_gluePoint {q : Point P.count} (hk : C.kind q.1 = .glued) :
    P.gapBefore (P.gluePoint q) = P.glueGap q.place := by
  refine Place.ext_val (by simp [gapBefore, Point.place, Pattern.glueGap, reverseGap]) ?_
  have := q.2.2
  simp only [gapBefore, Fin.val_castSucc, Pattern.glueGap, reverseGap, Point.place,
    Fin.val_succ, P.val_gluePoint hk]
  omega

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
  {s : Finset (Place P.count)} {out : List (Fin (C.cut P).size)} (hc : P.IsGroupChain m s out)
include h hedge hc

/-- Off the core the unglued darts are glued into the core. -/
theorem inCore_glue_of_mem_chainDarts {d : Fin (C.cut P).size}
    (hd : d ∈ (C.cut P).chainDarts out) (hout : m.inCore (P.cutCode d) = false) :
    m.inCore (P.cutCode ((C.cut P).glue d)) = true := by
  classical
  have hpar : ∀ e, m.inCore (P.cutCode e) = false →
      m.inCore (P.cutCode ((C.cut P).next e)) = false := by
    intro e he
    rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not] at he ⊢
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    rw [cut_next, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_apply] at he
    exact isParallelGap_dartGap_next he
  have hstep : ∀ e, (C.cut P).kind e = .glued → m.inCore (P.cutCode e) = false →
      m.inCore (P.cutCode ((C.cut P).glue e)) = true →
      (C.cut P).kind ((C.cut P).next e) = .glued ∧
      m.inCore (P.cutCode ((C.cut P).next e)) = false ∧
      m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next e))) = true := by
    intro e hk he hg
    refine ⟨((C.cut P).kind_next e).trans hk, hpar e he, ?_⟩
    by_contra hn
    rw [Bool.not_eq_true] at hn
    have := hpar _ hn
    rw [show (C.cut P).next ((C.cut P).glue ((C.cut P).next e)) = (C.cut P).glue e from
      (C.cut P).next_glue_next e hk, hg] at this
    cases this
  have hW : ∀ o ∈ out, ∀ e, e = o ∨ e = (C.cut P).next o ∨
      e = (C.cut P).next ((C.cut P).next o) ∨
      e = (C.cut P).next ((C.cut P).next ((C.cut P).next o)) →
      m.inCore (P.cutCode e) = false ∧ m.inCore (P.cutCode ((C.cut P).glue e)) = true := by
    intro o ho e he
    have h₀ := And.intro (hc.quad o ho).1 (And.intro (hc.outside o ho) (hc.into o ho))
    have h₁ := hstep o h₀.1 h₀.2.1 h₀.2.2
    have h₂ := hstep _ h₁.1 h₁.2.1 h₁.2.2
    have h₃ := hstep _ h₂.1 h₂.2.1 h₂.2.2
    rcases he with rfl | rfl | rfl | rfl
    exacts [h₀.2, h₁.2, h₂.2, h₃.2]
  simp only [chainDarts, mem_union, mem_image, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ⟨o, ho, he⟩ | ⟨e, ⟨o, ho, he⟩, rfl⟩
  · exact (hW o ho d he).2
  · rw [(hW o ho e he).2] at hout
    cases hout

/-- A segment of the group is unglued exactly when it is at a port. -/
theorem seg_mem_chainDarts_iff {x : Place P.count} (hx : x ∈ s) :
    cutEquiv P (.seg x) ∈ (C.cut P).chainDarts out ↔ gapPair x ∈ m.portGaps := by
  refine ⟨fun hd => ?_, hc.port x hx⟩
  have hpar := hc.closed.parallel x hx
  have hout : m.inCore (P.cutCode (cutEquiv P (.seg x))) = false := by
    rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply, not_not]
    exact hpar
  have hg := h.inCore_glue_of_mem_chainDarts hedge hc hd hout
  have hk := (isUngluable_chainDarts hc.quad).kind _ hd
  rw [cut_kind] at hk
  rw [h.inCore_cutCode_iff hedge, cut_glue, Equiv.symm_apply_apply] at hg
  refine (h.mem_portGaps_iff hedge x).2 ⟨hpar, hk, ?_⟩
  simp only [cutKind] at hk
  simp only [cutGlue, hk, ↓reduceIte, dartGap] at hg
  exact hg

/-- **The cells of the group are closed** when the chain is unglued. -/
theorem glue_mem {d : Fin (C.cut P).size}
    (hd : d ∈ (C.cut P).productDarts (P.bundleVerticals s)) :
    d ∈ (C.cut P).chainDarts out ∨
      (C.cut P).glue d ∈ (C.cut P).productDarts (P.bundleVerticals s) := by
  classical
  have hs := hc.closed
  rw [hs.mem_productDarts_iff] at hd ⊢
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [Equiv.symm_apply_apply] at hd
  rw [cut_glue, Equiv.symm_apply_apply]
  have hport : ∀ x ∈ s, C.kind x.1 = .glued → ¬ P.IsParallelGap (P.glueGap x) →
      cutEquiv P (.seg x) ∈ (C.cut P).chainDarts out := fun x hx hk hn =>
    hc.port x hx ((h.mem_portGaps_iff hedge x).2 ⟨hs.parallel x hx, hk, hn⟩)
  rcases u with x | p | p
  · change x ∈ s at hd
    by_cases hk : C.kind x.1 = .glued
    · by_cases hy : P.IsParallelGap (P.glueGap x)
      · refine .inr ?_
        rw [cutGlue, if_pos hk]
        exact hs.step x hd _ ⟨hs.parallel x hd, hy, .inr (.inr ⟨hk, rfl⟩)⟩
      · exact .inl (hport x hd hk hy)
    · exact .inr (by rwa [cutGlue, if_neg hk])
  · change (P.arc p).place ∈ s at hd
    by_cases hk : C.kind p.1 = .glued
    · have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
      by_cases hy : P.IsParallelGap (P.glueGap (P.arc p).place)
      · refine .inr ?_
        rw [cutGlue, if_pos hk]
        show (P.arc (P.gluePoint (P.arc p))).place ∈ s
        rw [← stripMate_eq (gapBefore_gluePoint hk')]
        have hg := hs.step _ hd _ ⟨hs.parallel _ hd, hy, .inr (.inr ⟨hk', rfl⟩)⟩
        exact hs.step _ hg _ ⟨hy, hy.stripMate, .inr (.inl rfl)⟩
      · refine .inl (((isUngluable_chainDarts hc.quad).next_mem_iff _).1 ?_)
        rw [cut_next]
        exact hport _ hd hk' hy
    · exact .inr (by rwa [cutGlue, if_neg hk])
  · exact .inr hd

/-- **Away from the ports the marks stay** at a vertical and at the end of its side. -/
theorem mark_unglue_seg (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts out))
    {x : Place P.count} (hx : x ∈ s)
    (hfree : ∀ y ∈ s, circleSetoid P.flipGap P.glueIn x y → gapPair y ∉ m.portGaps) :
    ((C.cut P).unglue hQ).mark (cutEquiv P (.seg x)) = (C.cut P).mark (cutEquiv P (.seg x)) ∧
      ((C.cut P).unglue hQ).mark ((C.cut P).next (cutEquiv P (.seg x))) =
        (C.cut P).mark ((C.cut P).next (cutEquiv P (.seg x))) := by
  classical
  set W := (C.cut P).chainDarts out
  have hxW : cutEquiv P (.seg x) ∉ W := fun e =>
    hfree x hx (Setoid.refl' _ x) ((h.seg_mem_chainDarts_iff hedge hc hx).1 e)
  have key : ∀ (d : Fin (C.cut P).size) (T : Fin (C.cut P).size → Prop), T d →
      (∀ e, T e → T ((C.cut P).flip e) ∧ (e ∉ W ∧ T ((C.cut P).glue e))) →
      ((C.cut P).unglue hQ).mark d = (C.cut P).mark d := by
    intro d T hd hT
    rw [Bool.eq_iff_iff, mark_unglue, IsUngluable.IsUnglueMarked]
    refine ⟨fun hm => hm.elim id ?_, .inl⟩
    rintro ⟨y, -, hy, -, hyW, -⟩
    have hclosed : ∀ e, T e → T (hQ.keptGlue e) := fun e he => by
      rw [hQ.keptGlue_apply, if_neg (hT e he).2.1]
      exact (hT e he).2.2
    have := (circleSetoid_le (r := Setoid.ker T)
      (fun e => propext ⟨fun he => (hT e he).1, fun he => by
        simpa [(C.cut P).flip_flip] using (hT _ he).1⟩)
      (fun e => propext ⟨hclosed e, fun he => by
        simpa [hQ.keptGlue_keptGlue] using hclosed _ he⟩) hy : T d = T y)
    exact absurd hyW (hT y (this ▸ hd)).2.1
  constructor
  · refine key _ (fun e => ∃ y ∈ s, circleSetoid P.flipGap P.glueIn x y ∧
      cutEquiv P (.seg y) = e) ⟨x, hx, Setoid.refl' _ x, rfl⟩ ?_
    rintro _ ⟨y, hy, hxy, rfl⟩
    have hyW : cutEquiv P (.seg y) ∉ W := fun e =>
      hfree y hy hxy ((h.seg_mem_chainDarts_iff hedge hc hy).1 e)
    refine ⟨⟨_, (hc.closed.mem_flipGap_iff y).1 hy,
      Setoid.trans' _ hxy (circleSetoid_left _ _ y), (cut_flip_seg y).symm⟩, hyW, ?_⟩
    rw [cut_glue, cutGlue]
    split_ifs with hk
    · have hpar : P.IsParallelGap (P.glueGap y) := by
        by_contra hn
        exact hfree y hy hxy ((h.mem_portGaps_iff hedge y).2
          ⟨hc.closed.parallel y hy, hk, hn⟩)
      refine ⟨P.glueGap y, ?_, Setoid.trans' _ hxy ?_, rfl⟩
      · exact hc.closed.step y hy _
          ⟨hc.closed.parallel y hy, hpar, .inr (.inr ⟨hk, rfl⟩)⟩
      · have e : P.glueIn y = P.glueGap y := if_pos ⟨hc.closed.parallel y hy, hk, hpar⟩
        exact e ▸ circleSetoid_right P.flipGap P.glueIn y
    · exact ⟨y, hy, hxy, rfl⟩
  · set e₁ := (C.cut P).next (cutEquiv P (.seg x)) with he₁
    have h₁ : e₁ ∉ W := fun e => hxW ((hQ.next_mem_iff _).1 e)
    obtain ⟨q, -, hq, -⟩ := (hc.closed.parallel x hx).isStrip.cutNext_cutNext
    have he : e₁ = cutEquiv P (.along q) := by rw [he₁, cut_next, hq]
    have hf : ∀ r, (C.cut P).glue ((C.cut P).flip (cutEquiv P (.along r))) =
        (C.cut P).flip (cutEquiv P (.along r)) := fun r => by
      rw [cut_flip, cut_glue]
      rfl
    obtain ⟨r, hr⟩ : ∃ r, (C.cut P).glue e₁ = cutEquiv P (.along r) := by
      rw [he, cut_glue, cutGlue]
      split_ifs
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    have hlake : ∀ e : Fin (C.cut P).size, (C.cut P).glue e = e → e ∉ W := fun e he hW =>
      ((C.cut P).glue_ne_iff e).2 (hQ.kind e hW) he
    refine key e₁ (fun e => e = e₁ ∨ e = (C.cut P).flip e₁ ∨ e = (C.cut P).glue e₁ ∨
      e = (C.cut P).flip ((C.cut P).glue e₁)) (.inl rfl) ?_
    have hf₁ : (C.cut P).glue ((C.cut P).flip e₁) = (C.cut P).flip e₁ := by rw [he, hf]
    have hf₂ : (C.cut P).glue ((C.cut P).flip ((C.cut P).glue e₁)) =
        (C.cut P).flip ((C.cut P).glue e₁) := by rw [hr, hf]
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨.inr (.inl rfl), h₁, .inr (.inr (.inl rfl))⟩
    · refine ⟨.inl ((C.cut P).flip_flip _), hlake _ hf₁, ?_⟩
      rw [hf₁]
      exact .inr (.inl rfl)
    · exact ⟨.inr (.inr (.inr rfl)), fun e => h₁ ((hQ.glue_mem_iff _).1 e),
        .inl ((C.cut P).glue_glue _)⟩
    · refine ⟨.inr (.inr (.inl ((C.cut P).flip_flip _))), hlake _ hf₂, ?_⟩
      rw [hf₂]
      exact .inr (.inr (.inr rfl))

end IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

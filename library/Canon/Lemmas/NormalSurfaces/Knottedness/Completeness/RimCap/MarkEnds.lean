/-
The corners of a band disc from which a marked edge rises.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Vertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimSide

/-!
# The marked edges rising from a band disc

With the quads unglued, the edge rising from a corner of the disc is marked exactly where the corner
has an end in a lake that is on the rim or on a marked edge. On the rim a corner has one such end,
inside two, crossed oppositely. So these corners are named by the ends on the rim in lakes and the
marked inner ones crossed upwards, as many as the arcs in the lakes and the marks crossed together.

## Main definitions

* `PatternedComplex.Pattern.IsRiseEnd`: the ends naming these corners.
* `PatternedComplex.Pattern.riseBase`: the side of such an end that is crossed downwards.

## Main results

* `IsBallRim.card_isRiseEnd`: their number.
* `IsBallRim.markDegree_along_mem`, `IsBallRim.markDegree_riseDart_mem`: at the corners of the upper
  copy and of the sheet above no, two or three marks meet, three exactly over those ends.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A : Point P.count → Prop)

/-- An end in a lake from which a marked edge rises: on the rim, or on a marked edge inside and
crossed upwards. -/
def IsRiseEnd (a : Point P.count) : Prop :=
  A a ∧ C.kind a.1 = .lake ∧
    (P.IsRim A a ∨ (C.mark a.1 = true ∧ P.IsInner A a ∧ s a = true))

/-- The side of a point on the same corner that is crossed downwards. -/
def riseBase (a : Point P.count) : Point P.count :=
  if s a then P.flipPoint a else a

variable {P s A}

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- The side crossed downwards is on the same corner of the disc. -/
theorem riseBase_spec {a : Point P.count} (ha : A a) :
    A (P.riseBase s a) ∧ s (P.riseBase s a) = false ∧
      P.rimCornerSetoid A a (P.riseBase s a) := by
  unfold riseBase
  cases hs : s a
  · exact ⟨ha, hs, Setoid.refl' _ _⟩
  · exact ⟨(h.disc.flip a).2 ha, by simp [h.coorient.flip, hs],
      circleSetoid_left P.flipPoint (P.pieceGlue fun q => A q ∧ A (P.gluePoint q)) a⟩

/-- An end of the rim in a lake has its other side on the frontier. -/
theorem isFrontier_flip_of_lake (hG : C.IsGoodStage) {a : Point P.count} (ha : A a)
    (hk : C.kind a.1 = .lake) (hr : P.IsRim A a) : P.IsFrontier A (P.flipPoint a) := by
  refine ⟨(h.disc.flip a).2 ha, fun hg => ?_⟩
  have hfix : ∀ x : Point P.count, C.kind x.1 = .lake → P.gluePoint x = x := fun x hx =>
    P.gluePoint_eq_self (by rw [hx]; decide)
  -- the point has these four sides
  set x₁ := P.flipPoint a
  set x₂ := P.gluePoint x₁
  set x₃ := P.flipPoint x₂
  let S : Point P.count → Prop := fun x => x = a ∨ x = x₁ ∨ x = x₂ ∨ x = x₃
  have hS : ∀ x, S x → S (P.flipPoint x) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (P.flipPoint_flipPoint a)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (P.flipPoint_flipPoint x₂)))
  have hg₃ : P.gluePoint x₃ = a ∨ P.gluePoint x₃ = x₃ := by
    by_cases hk₁ : C.kind x₁.1 = .glued
    · refine Or.inr (hfix _ ?_)
      rw [show x₃.1 = C.flip (C.glue x₁.1) by simp [x₃, x₂], hG.steady _ hk₁,
        show C.flip x₁.1 = a.1 by simp [x₁, C.flip_flip], hk]
    · exact Or.inl (by
        rw [show x₃ = P.flipPoint x₁ from congrArg P.flipPoint (P.gluePoint_eq_self hk₁),
          show P.flipPoint x₁ = a from P.flipPoint_flipPoint a, hfix a hk])
  have hT : ∀ x, S x → S (P.gluePoint x) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Or.inl (hfix _ hk)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (P.gluePoint_gluePoint x₁))
    · exact hg₃.imp id fun e => Or.inr (Or.inr e)
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker S :=
    circleSetoid_le (fun x => propext ⟨hS x, fun e => P.flipPoint_flipPoint x ▸ hS _ e⟩)
      fun x => propext ⟨hT x, fun e => P.gluePoint_gluePoint x ▸ hT _ e⟩
  obtain ⟨-, q, hq, hn⟩ := hr
  rcases Eq.mp (hle hq) (Or.inl rfl : S a) with rfl | rfl | rfl | rfl
  exacts [hn ha, hn ((h.disc.flip a).2 ha), hn hg, hn ((h.disc.flip _).2 hg)]

variable (hG : C.IsGoodStage)
include hG

/-- **A rise is marked exactly over such an end.** -/
theorem mark_riseDart_iff {x : Point P.count} (hx : P.IsCornerEnd A x) :
    h.opened.mark (P.riseDart s x) = true ↔
      ∃ a, P.IsRiseEnd s A a ∧ P.rimCornerSetoid A x a := by
  have hmark : ∀ a, A a → (h.opened.mark (P.riseDart s a) = true ↔
      (C.mark a.1 = true ∨ (P.IsFrontier A a ∧ C.kind (C.flip a.1) = .lake) ∨
        (P.IsFrontier A (P.flipPoint a) ∧ C.kind a.1 = .lake))) := fun a ha =>
    h.mark_seg_upperGap hG ha
  constructor
  · intro hm
    obtain ⟨a, hxa, ha, hka, hgood⟩ : ∃ a, P.rimCornerSetoid A x a ∧ A a ∧
        C.kind a.1 = .lake ∧ (P.IsRim A a ∨ C.mark a.1 = true) := by
      rcases (hmark x hx.1).1 hm with hm | ⟨hf, hk⟩ | ⟨hf, hk⟩
      · exact ⟨x, Setoid.refl' _ _, hx.1, (hG.marksOnSeams x.1 hm).1, Or.inr hm⟩
      · exact ⟨P.flipPoint x, circleSetoid_left _ _ x, (h.disc.flip x).2 hx.1,
          by rwa [fst_flipPoint], Or.inl ((isRim_congr (circleSetoid_left _ _ x)).1 hf.isRim)⟩
      · exact ⟨x, Setoid.refl' _ _, hx.1, hk,
          Or.inl ((isRim_congr (circleSetoid_left _ _ x)).2 hf.isRim)⟩
    rcases isInner_or_isRim (P := P) ha with hi | hr
    swap
    · exact ⟨a, ⟨ha, hka, Or.inl hr⟩, hxa⟩
    have hma := hgood.resolve_left hi.not_isRim
    cases hsa : s a
    swap
    · exact ⟨a, ⟨ha, hka, Or.inr ⟨hma, hi, hsa⟩⟩, hxa⟩
    -- the other end is crossed upwards
    obtain ⟨y, hy, -, hay, hsy, -, -⟩ := h.exists_cornerMate (x := a) ⟨ha, Or.inl hka⟩
    have hnr : ¬ P.IsRim A y := fun e => hi.not_isRim ((h.isRim_iff_of_corner hay).2 e)
    have hky : C.kind y.1 = .lake := hy.2.resolve_right fun e => hnr e.isRim
    have hym : C.mark y.1 = true := by
      refine ((hmark y hy.1).1 ?_).resolve_right fun e => ?_
      · rw [← h.mark_riseDart_congr hay]
        exact (hmark a ha).2 (Or.inl hma)
      · rcases e with ⟨e, -⟩ | ⟨e, -⟩
        · exact hnr e.isRim
        · exact hnr ((isRim_congr (circleSetoid_left _ _ y)).2 e.isRim)
    exact ⟨y, ⟨hy.1, hky, Or.inr ⟨hym, (isInner_or_isRim hy.1).resolve_right hnr,
      by rw [hsy, hsa]; rfl⟩⟩, Setoid.trans' _ hxa hay⟩
  · rintro ⟨a, ⟨ha, hk, hr | ⟨hm, -⟩⟩, hxa⟩ <;> rw [h.mark_riseDart_congr hxa, hmark a ha]
    · exact Or.inr (Or.inr ⟨h.isFrontier_flip_of_lake hG ha hk hr, hk⟩)
    · exact Or.inl hm

/-- **A corner holds one such end at most.** -/
theorem eq_of_isRiseEnd {a a' : Point P.count} (ha : P.IsRiseEnd s A a)
    (ha' : P.IsRiseEnd s A a') (e : P.rimCornerSetoid A a a') : a = a' := by
  obtain ⟨y, -, -, -, hsy, -, huniq⟩ := h.exists_cornerMate (x := a) ⟨ha.1, Or.inl ha.2.1⟩
  rcases huniq a' ⟨ha'.1, Or.inl ha'.2.1⟩ e with e' | rfl
  · exact e'.symm
  exfalso
  rcases ha.2.2 with hr | ⟨-, hi, hs⟩
  · have hf := h.isFrontier_flip_of_lake hG ha.1 ha.2.1 hr
    rcases huniq _ ⟨hf.1, Or.inr hf⟩ (circleSetoid_left _ _ a) with e' | e'
    · exact P.flipPoint_ne a e'
    · rw [← e'] at ha'
      exact absurd (ha'.2.1.symm.trans hf.kind_eq) (by decide)
  · rcases ha'.2.2 with hr | ⟨-, -, hs'⟩
    · exact hi.not_isRim ((h.isRim_iff_of_corner e).2 hr)
    · rw [hs, hs'] at hsy
      cases hsy

omit hG in
/-- **There are as many such ends as arcs in the lakes and marks crossed inside.** -/
theorem card_isRiseEnd :
    Nat.card {a // P.IsRiseEnd s A a} = P.lakeEnds A + P.innerMarks A := by
  classical
  let M : Point P.count → Prop := fun p =>
    A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p
  -- the two marked ends at an inner point are crossed oppositely
  have hother : ∀ a, M a → ∃ v, M v ∧ s v = !s a ∧
      circleSetoid P.flipPoint P.gluePoint a v ∧ v ≠ a := fun a ⟨_, hk, hm, hi⟩ => by
    obtain ⟨v, hne, hkv, hc, hsv, hmv, -⟩ := exists_other_lakePoint h.coorient hk
    exact ⟨v, ⟨hi v hc, hkv, hmv.trans hm, fun q hq => hi q (Setoid.trans' _ hc hq)⟩, hsv, hc, hne⟩
  choose o ho₁ ho₂ ho₃ ho₄ using hother
  have hoo : ∀ a (ha : M a), o _ (ho₁ a ha) = a := fun a ha => by
    obtain ⟨v, -, -, -, -, -, huniq⟩ := exists_other_lakePoint h.coorient ha.2.1
    have hv := (huniq _ (ho₁ a ha).2.1 (ho₃ a ha)).resolve_left (ho₄ a ha)
    have hw := huniq _ (ho₁ _ (ho₁ a ha)).2.1 (Setoid.trans' _ (ho₃ a ha) (ho₃ _ (ho₁ a ha)))
    exact hw.resolve_right fun e => ho₄ _ (ho₁ a ha) (e.trans hv.symm)
  let e : {a // M a ∧ s a = true} ≃ {a // M a ∧ ¬ s a = true} :=
    { toFun := fun a => ⟨o a.1 a.2.1, ho₁ _ _, by simp [ho₂ _ a.2.1, a.2.2]⟩
      invFun := fun a => ⟨o a.1 a.2.1, ho₁ _ _, by
        simp [ho₂ _ a.2.1, Bool.eq_false_iff.2 a.2.2]⟩
      left_inv := fun a => Subtype.ext (hoo a.1 a.2.1)
      right_inv := fun a => Subtype.ext (hoo a.1 a.2.1) }
  have h₁ : Nat.card {a // M a} = 2 * Nat.card {a // M a ∧ s a = true} := by
    have h₀ := Nat.card_congr e
    have hsplit :=
      Nat.card_congr (Equiv.sumCompl fun a : {a // M a} => s a.1 = true)
    rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter M fun a => s a = true),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter M fun a => ¬ s a = true),
      ← h₀] at hsplit
    omega
  have h₂ : Nat.card {a // P.IsRiseEnd s A a} =
      P.lakeEnds A + Nat.card {a // M a ∧ s a = true} := by
    rw [lakeEnds, ← Nat.card_sum]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun p => ?_).trans
      (subtypeOrEquiv (fun p => A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p)
        (fun p => M p ∧ s p = true) ?_))
    · constructor
      · rintro ⟨ha, hk, hr | ⟨hm, hi, hs⟩⟩
        exacts [Or.inl ⟨ha, hk, hr⟩, Or.inr ⟨⟨ha, hk, hm, hi⟩, hs⟩]
      · rintro (⟨ha, hk, hr⟩ | ⟨⟨ha, hk, hm, hi⟩, hs⟩)
        exacts [⟨ha, hk, Or.inl hr⟩, ⟨ha, hk, Or.inr ⟨hm, hi, hs⟩⟩]
    · exact Pi.disjoint_iff.2 fun p =>
        Prop.disjoint_iff.2 fun ⟨h₁, h₂⟩ => h₂.1.2.2.2.not_isRim h₁.2.2
  rw [h₂, innerMarks]
  change _ = _ + Nat.card {a // M a} / 2
  omega

omit hG in
/-- At the rim every corner has an end crossed upwards. -/
theorem exists_upEnd_of_isRim {u : Point P.count} (hu : A u) (hr : P.IsRim A u) :
    ∃ x, P.IsCornerEnd A x ∧ s x = true ∧ P.rimCornerSetoid A u x := by
  obtain ⟨y, hy, huy⟩ := h.exists_frontier_of_isRim hu hr
  cases hsy : s y
  · obtain ⟨z, hz, -, hyz, hsz, -, -⟩ := h.exists_cornerMate (x := y) ⟨hy.1, Or.inr hy⟩
    exact ⟨z, hz, by rw [hsz, hsy]; rfl, Setoid.trans' _ huy hyz⟩
  · exact ⟨y, ⟨hy.1, Or.inr hy⟩, hsy, huy⟩

/-- **The marks at a corner of the upper copy.** -/
theorem markDegree_along_mem {u : Point P.count} (hu : A u) (hud : s u = false) :
    h.opened.markDegree (cutEquiv P (.along u)) ∈ ({0, 2, 3} : Finset ℕ) ∧
      (h.opened.markDegree (cutEquiv P (.along u)) = 3 ↔
        ∃ a, P.IsRiseEnd s A a ∧ P.rimCornerSetoid A u a) := by
  by_cases hx : ∃ x, P.IsCornerEnd A x ∧ s x = true ∧ P.rimCornerSetoid A u x
  · obtain ⟨x, hx, hsx, hux⟩ := hx
    have e : h.opened.markDegree (cutEquiv P (.along u)) =
        if h.opened.mark (P.riseDart s x) then 3 else 2 := h.markDegree_along hG hu hud hx hsx hux
    have hiff : (∃ a, P.IsRiseEnd s A a ∧ P.rimCornerSetoid A u a) ↔
        h.opened.mark (P.riseDart s x) = true :=
      Iff.trans ⟨fun ⟨a, ha, hua⟩ => ⟨a, ha, Setoid.trans' _ (Setoid.symm' _ hux) hua⟩,
        fun ⟨a, ha, hxa⟩ => ⟨a, ha, Setoid.trans' _ hux hxa⟩⟩ (h.mark_riseDart_iff hG hx).symm
    rw [hiff, e]
    cases h.opened.mark (P.riseDart s x) <;> simp
  · have hno : ∀ x, P.rimCornerSetoid A u x → ¬ P.IsCornerEnd A x := by
      intro y huy hy
      cases hsy : s y
      · obtain ⟨z, hz, -, hyz, hsz, -, -⟩ := h.exists_cornerMate hy
        exact hx ⟨z, hz, by rw [hsz, hsy]; rfl, Setoid.trans' _ huy hyz⟩
      · exact hx ⟨y, hy, hsy, huy⟩
    have e : h.opened.markDegree (cutEquiv P (.along u)) = 0 :=
      h.markDegree_along_eq_zero hG hu hud hno
    rw [e]
    exact ⟨by simp, iff_of_false (by simp) fun ⟨a, ha, hua⟩ =>
      hno a hua ⟨ha.1, Or.inl ha.2.1⟩⟩

/-- **The marks at a corner of the sheet above.** -/
theorem markDegree_riseDart_mem {u : Point P.count} (hu : A u) (hr : P.IsRim A u)
    (hud : s u = false) :
    h.opened.markDegree (P.riseDart s u) ∈ ({0, 2, 3} : Finset ℕ) ∧
      (h.opened.markDegree (P.riseDart s u) = 3 ↔
        ∃ a, P.IsRiseEnd s A a ∧ P.rimCornerSetoid A u a) := by
  obtain ⟨x, hx, hsx, hux⟩ := h.exists_upEnd_of_isRim hu hr
  have e := h.markDegree_riseDart_of_isRim hG hu hr hud hx hsx hux
  have hiff : (∃ a, P.IsRiseEnd s A a ∧ P.rimCornerSetoid A u a) ↔
      h.opened.mark (P.riseDart s x) = true :=
    Iff.trans ⟨fun ⟨a, ha, hua⟩ => ⟨a, ha, Setoid.trans' _ (Setoid.symm' _ hux) hua⟩,
      fun ⟨a, ha, hxa⟩ => ⟨a, ha, Setoid.trans' _ hux hxa⟩⟩ (h.mark_riseDart_iff hG hx).symm
  rw [hiff, e]
  cases h.opened.mark (P.riseDart s x) <;> simp

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

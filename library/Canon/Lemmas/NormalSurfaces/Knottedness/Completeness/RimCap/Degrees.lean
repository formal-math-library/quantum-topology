/-
The marks at the vertices of the lakes over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Forest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.MarkEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Tails

/-!
# The marks at the vertices of the lakes over a band disc

At the vertices of the lakes over the disc no, two or three marks meet. Three meet at the corners
of the upper copy over which a marked edge rises, at those of the sheet above with such an edge, and
perhaps at one vertex in the side `true`: the marks there make no circle and come out at one place
over each of those edges, so they branch just when there are three of them. So the branches make
none, four or six vertices, by the arcs in the lakes and the marks crossed.

## Main results

* `IsBallRim.markDegree_mem`, `IsBallRim.ncard_branches`: the marks at the vertices.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- A marked lake dart with a gap of the colour `true`. -/
private abbrev TrueMark (h : P.IsBallRim s A) (col : Place h.parallel.count → Bool) :=
  {d : Fin (C.cut P).size //
    (C.cut P).kind d = .lake ∧ IsTrueDart col d ∧ h.opened.mark d = true}

namespace IsBallRim

variable (h : P.IsBallRim s A) (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)

include h in
/-- The segment on the upper side names its point among those ends. -/
private theorem eq_of_riseDart_eq {a a' : Point P.count} (ha : P.IsRiseEnd s A a)
    (ha' : P.IsRiseEnd s A a') (e : P.riseDart s a = P.riseDart s a') : a = a' := by
  have e' : P.upperGap s a = P.upperGap s a' := CutDart.seg.inj ((cutEquiv P).injective e)
  rcases ha.2.2 with hr | ⟨-, -, hs⟩
  · exact (h.disc.apart a a' hr ha'.1 e').symm
  rcases ha'.2.2 with hr | ⟨-, -, hs'⟩
  · exact h.disc.apart a' a hr ha.1 e'.symm
  rw [upperGap_of_up hs, upperGap_of_up hs'] at e'
  exact place_injective e'

open Classical in
/-- The dart at which the marks of the side `true` come out over such an end. -/
private noncomputable def exitDart (P : C.Pattern) (s : Point P.count → Bool)
    (A : Point P.count → Prop) (a : Point P.count) : Fin (C.cut P).size :=
  if P.IsRim A a then
    if s a then (C.cut P).rot (P.riseDart s (P.flipPoint a))
    else (C.cut P).rot ((C.cut P).rot (P.riseDart s a))
  else P.riseDart s a

include h in
/-- The three forms of such a dart. -/
private theorem exitDart_spec {a : Point P.count} (ha : P.IsRiseEnd s A a) :
    ∃ u, exitDart P s A a = cutEquiv P u ∧
      P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u ∧
      ((P.IsRim A a ∧ s a = true ∧ ∃ q, u = .along q) ∨
        (P.IsRim A a ∧ s a = false ∧ ∃ r, u = .beside r) ∨
        (¬ P.IsRim A a ∧ ∃ x, u = .seg x)) := by
  obtain ⟨hA, hk, hcase⟩ := ha
  have hI : A a ∧ A (P.gluePoint a) :=
    ⟨hA, by rwa [P.gluePoint_eq_self (by rw [hk]; decide)]⟩
  unfold exitDart
  by_cases hr : P.IsRim A a
  · rw [if_pos hr]
    have hcr := (isCutRim_iff_isRim h.disc.flip).2 hr
    cases hs : s a
    · rw [if_neg (by simp)]
      obtain ⟨r, hr'⟩ := h.exists_beside (x := a) (Or.inr hr)
      refine ⟨.beside r, hr', ⟨a, hA, hcr, hI, hs, ?_⟩, Or.inr (Or.inl ⟨hr, rfl, r, rfl⟩)⟩
      have := congrArg (C.cut P).rot hr'
      rw [(C.cut P).rot_rot_rot, cut_rot, riseDart, upperGap_of_down hs] at this
      exact CutDart.seg.inj ((cutEquiv P).injective this)
    · rw [if_pos rfl]
      obtain ⟨q, -, hq, -⟩ := h.exists_above_up hr hs
      obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hq
      refine ⟨.along q, ?_, ⟨a, hA, hcr, hI, hs, hq.symm⟩, Or.inl ⟨hr, rfl, q, rfl⟩⟩
      rw [rot_riseDart h.coorient, P.flipPoint_flipPoint, upperGap_of_up hs,
        P.cutNext_seg_eq_along e₁ e₂]
  · rw [if_neg hr]
    have hs := (hcase.resolve_left hr).2.2
    exact ⟨.seg a.place, by rw [riseDart, upperGap_of_up hs],
      ⟨a, hA, fun e => hr ((isCutRim_iff_isRim h.disc.flip).1 e), hs, rfl⟩,
      Or.inr (Or.inr ⟨hr, _, rfl⟩)⟩

include h in
/-- A disc without lake ends crosses no mark. -/
theorem innerMarks_eq_zero_of_lakeEnds_eq_zero (h0 : P.lakeEnds A = 0) : P.innerMarks A = 0 := by
  have : IsEmpty {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p} :=
    ⟨fun p => kind_ne_lake_of_lakeEnds_lt h.disc.arc h.disc.flip h.disc.connected
      h.disc.exists_frontier h.disc.openEuler_eq h.disc.crossings_le (by omega) p.2.1 p.2.2.1⟩
  rw [innerMarks, Nat.card_of_isEmpty, Nat.zero_div]

include hG hcol hfalse in
/-- **The marks of the side `true` come out at one place over each such end.** -/
private theorem card_exits :
    Nat.card {d : {d : Fin (C.cut P).size //
        (C.cut P).kind d = .lake ∧ IsTrueDart col d ∧ h.opened.mark d = true} //
      col ⟨d.1, 0⟩ = false} = P.lakeEnds A + P.innerMarks A := by
  rw [← h.card_isRiseEnd]
  have hmark : ∀ a, P.IsRiseEnd s A a → (C.cut P).kind (exitDart P s A a) = .lake ∧
      h.opened.mark (exitDart P s A a) = true := by
    intro a ha
    obtain ⟨u, hu, -, hform⟩ := h.exitDart_spec ha
    obtain ⟨hA, hk, hcase⟩ := ha
    have hend : P.IsCornerEnd A a := ⟨hA, Or.inl hk⟩
    unfold exitDart at hu ⊢
    rcases hform with ⟨hr, hs, q, rfl⟩ | ⟨hr, hs, r, rfl⟩ | ⟨hr, x, rfl⟩
    · rw [if_pos hr, if_pos hs] at hu ⊢
      refine ⟨?_, ((h.mark_at_corner hG ((h.disc.flip a).2 hA)
        (Or.inr ((isRim_congr (circleSetoid_left _ _ a)).1 hr))).1.2
          (by rwa [P.flipPoint_flipPoint])).2⟩
      rw [PatternedComplex.kind_rot, h.flip_riseDart, P.flipPoint_flipPoint, kind_riseDart, hk]
    · rw [if_pos hr, if_neg (by simp [hs])] at hu ⊢
      exact ⟨by rw [hu, cut_kind]; rfl, ((h.mark_at_corner hG hA (Or.inr hr)).2.2 hend).2⟩
    · rw [if_neg hr] at hu ⊢
      exact ⟨(kind_riseDart a).trans hk,
        (h.mark_seg_upperGap hG hA).2 (Or.inl (hcase.resolve_left hr).1)⟩
  have htail : ∀ a, P.IsRiseEnd s A a →
      IsTrueDart col (exitDart P s A a) ∧ col ⟨exitDart P s A a, 0⟩ = false := by
    intro a ha
    obtain ⟨u, hu, ht, -⟩ := h.exitDart_spec ha
    have hk := (hmark a ha).1
    rw [hu, cut_kind] at hk
    rw [hu]
    exact ⟨h.isTrueDart_of_discTail hcol hfalse hk ht, hfalse u hk (Or.inr (Or.inl ht))⟩
  refine (Nat.card_eq_of_bijective (fun a : {a // P.IsRiseEnd s A a} =>
    (⟨⟨exitDart P s A a.1, (hmark _ a.2).1, (htail _ a.2).1, (hmark _ a.2).2⟩,
      (htail _ a.2).2⟩ : {d : TrueMark h col // col ⟨d.1, 0⟩ = false})) ⟨?_, ?_⟩).symm
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ e
    refine Subtype.ext ?_
    have e' : exitDart P s A a = exitDart P s A a' :=
      congrArg (fun d : {d : TrueMark h col // col ⟨d.1, 0⟩ = false} => d.1.1) e
    obtain ⟨u, hu, -, hform⟩ := h.exitDart_spec ha
    obtain ⟨u', hu', -, hform'⟩ := h.exitDart_spec ha'
    rw [hu, hu'] at e'
    obtain rfl := (cutEquiv P).injective e'
    have e := hu.trans hu'.symm
    unfold exitDart at e
    rcases hform with ⟨hr, hs, q, rfl⟩ | ⟨hr, hs, r, rfl⟩ | ⟨hr, x, rfl⟩ <;>
      rcases hform' with ⟨hr', hs', q', hu''⟩ | ⟨hr', hs', r', hu''⟩ | ⟨hr', x', hu''⟩ <;>
      cases hu''
    · rw [if_pos hr, if_pos hs, if_pos hr', if_pos hs'] at e
      have e₂ : P.upperGap s (P.flipPoint a) = P.upperGap s (P.flipPoint a') :=
        CutDart.seg.inj ((cutEquiv P).injective ((C.cut P).rot.injective e))
      exact (P.flipPoint.injective (h.disc.apart _ _
        ((isRim_congr (circleSetoid_left _ _ a)).1 hr) ((h.disc.flip a').2 ha'.1) e₂)).symm
    · rw [if_pos hr, if_neg (by simp [hs]), if_pos hr', if_neg (by simp [hs'])] at e
      exact h.eq_of_riseDart_eq ha ha' ((C.cut P).rot.injective ((C.cut P).rot.injective e))
    · rw [if_neg hr, if_neg hr'] at e
      exact h.eq_of_riseDart_eq ha ha' e
  · rintro ⟨⟨d, hk, ht, hm⟩, h0⟩
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective d
    have hk' : P.cutKind v = .lake := (cut_kind P v).symm.trans hk
    have hv := h.discTail_of_col_eq_false hcol hfalse hk' ht h0
    have hm' : (C.cut P).mark (cutEquiv P v) = true :=
      (h.mark_opened_of_isTrueDart hcol hfalse hG hk ht).symm.trans hm
    rw [cut_mark] at hm'
    suffices key : ∃ a, P.IsRiseEnd s A a ∧ exitDart P s A a = cutEquiv P v by
      obtain ⟨a, ha, e⟩ := key
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext e)⟩
    rcases v with x | q | r
    · obtain ⟨p, hA, hnr, hsp, rfl⟩ := hv
      have hr : ¬ P.IsRim A p := fun e => hnr ((isCutRim_iff_isRim h.disc.flip).2 e)
      exact ⟨p, ⟨hA, hk', Or.inr ⟨hm', (isInner_or_isRim hA).resolve_right hr, hsp⟩⟩,
        by rw [exitDart, if_neg hr, riseDart, upperGap_of_up hsp]⟩
    · obtain ⟨p, hA, hr, -, hsp, e⟩ := hv
      have hr' := (isCutRim_iff_isRim h.disc.flip).1 hr
      obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 e.symm
      refine ⟨p, ⟨hA, ?_, Or.inl hr'⟩, ?_⟩
      · rw [show p.1 = q.1 from e₁.symm]
        exact hk'
      · rw [exitDart, if_pos hr', if_pos hsp, rot_riseDart h.coorient,
          P.flipPoint_flipPoint, upperGap_of_up hsp, P.cutNext_seg_eq_along e₁ e₂]
    · obtain ⟨a, hA, hr, -, hsa, e⟩ := hv
      have hr' := (isCutRim_iff_isRim h.disc.flip).1 hr
      have hkr : C.kind r.1 = .lake := of_decide_eq_true hm'
      refine ⟨a, ⟨hA, ?_, Or.inl hr'⟩, ?_⟩
      · rw [show a.1 = (P.arc r).1 from congrArg (fun z => z.1) e, P.kind_arc, hkr]
      · have e' : (C.cut P).rot (cutEquiv P (.beside r)) = P.riseDart s a := by
          rw [riseDart, upperGap_of_down hsa, e, cut_rot]; rfl
        rw [exitDart, if_pos hr', if_neg (by simp [hsa]), ← e', (C.cut P).rot_rot_rot]

section

include h hG

/-- Such ends over one corner are one. -/
private theorem eq_of_corner_riseBase {a a' : Point P.count} (ha : P.IsRiseEnd s A a)
    (ha' : P.IsRiseEnd s A a')
    (e : P.rimCornerSetoid A (P.riseBase s a) (P.riseBase s a')) : a = a' :=
  h.eq_of_isRiseEnd hG ha ha' (Setoid.trans' _ (h.riseBase_spec ha.1).2.2
    (Setoid.trans' _ e (Setoid.symm' _ (h.riseBase_spec ha'.1).2.2)))

include hcol

/-- A vertex with a dart of the side `false` has none of the side `true`. -/
private theorem apart_false_true {w x : Fin (C.cut P).size} (hw : ∃ y, (C.cut P).kind y = .lake ∧
      col ⟨y, 0⟩ = false ∧ h.opened.vertexSetoid w y) (hk : (C.cut P).kind x = .lake)
    (h0 : col ⟨x, 0⟩ = true) : ¬ h.opened.vertexSetoid w x := fun hwx => by
  obtain ⟨y, hy, hy0, hwy⟩ := hw
  rw [h.col_eq_of_vertexSetoid hG hcol hk hy
    (h.vertexSetoid_of_opened (Setoid.trans' _ (Setoid.symm' _ hwx) hwy)), h0] at hy0
  cases hy0

end

variable (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
  (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
include hG hcol hfalse htriv hnone

open Classical in
/-- A set of marked darts of the side `true` closed under the edges is not even at every vertex:
it would be a marked circle on a trivial side. -/
private theorem eq_empty_of_trueCircle (S : Finset (TrueMark h col))
    (h0 : ∀ d ∈ S, col ⟨d.1, 0⟩ = true) (m : TrueMark h col → TrueMark h col)
    (hm : ∀ d ∈ S, (m d).1 = (C.cut P).flip d.1 ∧ m d ∈ S)
    (heven : ∀ v : Quotient (Setoid.comap (fun d : TrueMark h col => d.1) h.opened.vertexSetoid),
      Even (S.filter fun d => ⟦d⟧ = v).card) : S = ∅ := by
  let r : Setoid (TrueMark h col) := h.opened.vertexSetoid.comap Subtype.val
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  have hcm : ∀ d : TrueMark h col, (C.cut P).mark d.1 = true := fun d =>
    (h.mark_opened_of_isTrueDart hcol hfalse hG d.2.1 d.2.2.1).symm.trans d.2.2.2
  by_contra hS0
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 hS0
  have hI : ∃ p, A p ∧ A (P.gluePoint p) := by
    by_contra hI
    obtain ⟨i, hi⟩ := a₀.2.2.1
    rw [hnone hI] at hi
    cases hi
  have hcnt : ∀ d ∈ S, h.parallel.count d.1 = 0 := by
    intro d hd
    obtain ⟨v, hv⟩ := (cutEquiv P).surjective d.1
    rw [← hv]
    have hk : P.cutKind v = .lake := by rw [← cut_kind, hv]; exact d.2.1
    refine h.count_parallel_eq_zero (fun ht => ?_) fun hh => ?_
    · have := hfalse v hk (Or.inr (Or.inl ht))
      rw [hv, h0 d hd] at this
      cases this
    · have hk' : P.cutKind (P.cutFlip v) = .lake := by
        rw [← cut_kind, ← cut_flip, hv]
        exact (hseam _ (hcm d)).2
      have := hfalse _ hk' (Or.inr (Or.inl hh))
      rw [← cut_flip, hv, ← (hm d hd).1, h0 (m d) (hm d hd).2] at this
      cases this
  refine Set.eq_empty_iff_forall_notMem.1 ((htriv hI).no_circle {u | ∃ a ∈ S, a.1 = u}
    (fun u ⟨a, ha, e⟩ => e ▸ ⟨⟨hcm a, a.2.1, h0 a ha⟩, hcnt a ha, (m a).1,
      ⟨m a, (hm a ha).2, rfl⟩, (hm a ha).1 ▸ (C.cut P).flip_ne _, ?_⟩) fun u ⟨a, ha, e⟩ => e ▸ ?_)
    a₀.1 ⟨a₀, ha₀, rfl⟩
  · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
    refine Place.ext_val (hm a ha).1 ?_
    simp [reverseGap, hcnt a ha]
  · have hc : Nat.card {e // e ∈ {u | ∃ a ∈ S, a.1 = u} ∧ (C.cut P).vertexSetoid a.1 e} =
        (S.filter fun x => ⟦x⟧ = (⟦a⟧ : Quotient r)).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      let φ : ↥(S.filter fun x => ⟦x⟧ = (⟦a⟧ : Quotient r)) →
          {e // e ∈ {u | ∃ a ∈ S, a.1 = u} ∧ (C.cut P).vertexSetoid a.1 e} := fun x =>
        ⟨x.1.1, ⟨x.1, (Finset.mem_filter.1 x.2).1, rfl⟩, h.vertexSetoid_of_opened
          (Setoid.symm' r (Quotient.exact (Finset.mem_filter.1 x.2).2))⟩
      refine (Nat.card_eq_of_bijective φ ⟨fun x y e =>
        Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e)), ?_⟩).symm
      rintro ⟨e, ⟨x, hx, rfl⟩, hv⟩
      exact ⟨⟨x, Finset.mem_filter.2 ⟨hx, Quotient.sound (Setoid.symm' _
        (h.vertexSetoid_opened_of_col_eq_true hG hcol hfalse a.2.1 (h0 a ha) hv))⟩⟩, rfl⟩
    exact hc ▸ heven _

open Classical in
/-- **The marks in the side `true`.** -/
private theorem trueMark_branches :
    (∀ d : Fin (C.cut P).size, (C.cut P).kind d = .lake → col ⟨d, 0⟩ = true →
      h.opened.markDegree d ∈ ({0, 2, 3} : Finset ℕ)) ∧
    Nat.card {d : Fin (C.cut P).size // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true ∧
        h.opened.mark d = true ∧ h.opened.markDegree d = 3} =
      if P.lakeEnds A + P.innerMarks A = 3 then 3 else 0 := by
  let D := TrueMark h col
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  have hcm : ∀ d : D, (C.cut P).mark d.1 = true := fun d =>
    (h.mark_opened_of_isTrueDart hcol hfalse hG d.2.1 d.2.2.1).symm.trans d.2.2.2
  have hne : ∀ d : D, (C.cut P).kind d.1 ≠ .glued := fun d => by rw [d.2.1]; decide
  have hmate : ∀ d : D, h.opened.boundaryMate d.1 = (C.cut P).boundaryMate d.1 ∧
      (C.cut P).boundaryMate d.1 = (C.cut P).flip d.1 := fun d =>
    ⟨(h.boundaryMate_opened_of_isTrueDart hcol hfalse d.2.1 d.2.2.1).1,
      boundaryMate_eq_flip (hne d) (by rw [(hseam _ (hcm d)).2]; decide)⟩
  let m : D → D := fun d => ⟨(C.cut P).boundaryMate d.1,
    by rw [(hmate d).2]; exact (hseam _ (hcm d)).2,
    (h.boundaryMate_opened_of_isTrueDart hcol hfalse d.2.1 d.2.2.1).2,
    by rw [← (hmate d).1]; exact (mark_boundaryMate (C := h.opened) d.1).trans d.2.2.2⟩
  let r : Setoid D := h.opened.vertexSetoid.comap Subtype.val
  let E : Finset D := Finset.univ.filter fun d => col ⟨d.1, 0⟩ = false
  have hE : ∀ d : D, d ∈ E ↔ col ⟨d.1, 0⟩ = false := fun d => by simp [E]
  have hcl : ∀ d : Fin (C.cut P).size, (C.cut P).kind d = .lake → col ⟨d, 0⟩ = true → ∀ e,
      h.opened.kind e = .lake → h.opened.vertexSetoid d e →
        (C.cut P).kind e = .lake ∧ col ⟨e, 0⟩ = true := by
    intro d hk h0 e he hde
    have hv := h.vertexSetoid_of_opened hde
    have hk' : (C.cut P).kind e = .lake :=
      (kind_unglue_of_not_mem _ (h.notMem_of_col_eq_true hG hcol hfalse hk h0 hv)).symm.trans he
    exact ⟨hk', (h.col_eq_of_vertexSetoid hG hcol hk hk' hv).trans h0⟩
  have hdeg : ∀ d : D, d ∉ E → h.opened.markDegree d.1 = Nat.card {e : D // r d e} := by
    intro d hd
    rw [hE, Bool.not_eq_false] at hd
    refine (Nat.card_coe_set_eq _).symm.trans ?_
    refine (Nat.card_eq_of_bijective (fun e : {e : D // r d e} => (⟨e.1.1,
      h.isUngluable_rimRegions.kind_unglue_of_lake e.1.2.1, e.1.2.2.2, e.2⟩ :
        {e | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧ h.opened.vertexSetoid d.1 e}))
      ⟨fun e e' he => ?_, fun e => ?_⟩).symm
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val he :))
    · obtain ⟨e, hk, hm, hv⟩ := e
      obtain ⟨hk', h0⟩ := hcl _ d.2.1 hd e hk hv
      exact ⟨⟨⟨e, hk', ⟨0, h0⟩, hm⟩, hv⟩, rfl⟩
  -- at every vertex inside two marks
  have htwo : ∀ d : D, d ∉ E → 2 ≤ Nat.card {e : D // r d e} := by
    intro d hd
    rw [hE, Bool.not_eq_false] at hd
    obtain ⟨e, hne', hel, hde⟩ := (hG.closedMarks.cut hG.separateCaps hG.steady P) d.1
      ⟨hcm d, d.2.1⟩
    have hv := (vertexSetoid_of_sameCycle_turn (hne d) hde).1
    have h0 := (h.col_eq_of_vertexSetoid hG hcol d.2.1 hel.2 hv).trans hd
    refine Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.2
      ⟨⟨d, Setoid.refl' _ _⟩, ⟨⟨e, hel.2, ⟨0, h0⟩,
        (h.mark_opened_of_isTrueDart hcol hfalse hG hel.2 ⟨0, h0⟩).trans hel.1⟩,
        h.vertexSetoid_opened_of_col_eq_true hG hcol hfalse d.2.1 hd hv⟩,
        fun e' => hne' ?_⟩)
    exact (congrArg (fun z => z.1.1) e').symm
  have hfree : ∀ S : Finset D, (∀ d ∈ S, d ∉ E ∧ m d ∉ E ∧ m d ∈ S) →
      (∀ v : Quotient r, Even (S.filter fun d => ⟦d⟧ = v).card) → S = ∅ := fun S hS heven =>
    h.eq_empty_of_trueCircle hG hcol hfalse htriv hnone S
      (fun d hd => Bool.not_eq_false _ ▸ mt (hE d).2 (hS d hd).1) m
      (fun d hd => ⟨(hmate d).2, (hS d hd).2.2⟩) heven
  have hexits : E.card = P.lakeEnds A + P.innerMarks A := by
    rw [← h.card_exits hG hcol hfalse, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun d => hE d)
  obtain ⟨hle, hcount, -⟩ := branches_of_forest (D := D) (m := m)
    (fun d => Subtype.ext ((C.cut P).boundaryMate_boundaryMate d.1))
    (fun d e => boundaryMate_ne (hne d) (congrArg Subtype.val e)) r (E := E)
    (fun x y hxy hx => by
      rw [hE] at hx ⊢
      exact (h.col_eq_of_vertexSetoid hG hcol x.2.1 y.2.1
        (h.vertexSetoid_of_opened hxy)).trans hx)
    hfree htwo (hexits ▸ h.disc.crossings_le)
  have hnE : ∀ (d) (hk : (C.cut P).kind d = .lake) (h0 : col ⟨d, 0⟩ = true)
      (hm : h.opened.mark d = true), (⟨d, hk, ⟨0, h0⟩, hm⟩ : D) ∉ E := fun d hk h0 hm e => by
    rw [hE] at e
    exact absurd (h0.symm.trans e) (by decide)
  refine ⟨fun d hk h0 => ?_, ?_⟩
  · by_cases hex : ∃ e, h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
        h.opened.vertexSetoid d e
    · obtain ⟨e, hek, hem, hde⟩ := hex
      obtain ⟨hk', h0'⟩ := hcl d hk h0 e hek hde
      let e' : D := ⟨e, hk', ⟨0, h0'⟩, hem⟩
      have hn : e' ∉ E := hnE e hk' h0' hem
      have h₁ := hle e' hn
      have h₂ := htwo e' hn
      rw [markDegree_eq_of_vertexSetoid hde, hdeg e' hn]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have e : h.opened.markDegree d = 0 := (Set.ncard_eq_zero (Set.toFinite _)).2
        (Set.eq_empty_iff_forall_notMem.2 fun e he => hex ⟨e, he⟩)
      simp [e]
  · rw [← hexits, ← hcount]
    have h0 : ∀ d : D, d ∉ E → col ⟨d.1, 0⟩ = true := fun d hd =>
      Bool.not_eq_false _ ▸ mt (hE d).2 hd
    exact Nat.card_congr
      { toFun := fun d => ⟨⟨d.1, d.2.1, ⟨0, d.2.2.1⟩, d.2.2.2.1⟩, hnE _ d.2.1 d.2.2.1 d.2.2.2.1,
          (hdeg _ (hnE _ d.2.1 d.2.2.1 d.2.2.2.1)).symm.trans d.2.2.2.2⟩
        invFun := fun d => ⟨d.1.1, d.1.2.1, h0 _ d.2.1, d.1.2.2.2,
          (hdeg _ d.2.1).trans d.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- **At a vertex of the lakes over the disc no, two or three marks meet.** -/
theorem markDegree_mem {d : Fin (C.cut P).size} (hd : IsCapLake s A col d) :
    h.opened.markDegree d ∈ ({0, 2, 3} : Finset ℕ) := by
  rcases h.exists_tail_of_isCapLake hcol hfalse hd with
    ⟨u, hu, hud, hv⟩ | ⟨u, hu, hr, hud, hv⟩ | ⟨hk, h0⟩
  · rw [← markDegree_eq_of_vertexSetoid hv]
    exact (h.markDegree_along_mem hG hu hud).1
  · rw [← markDegree_eq_of_vertexSetoid hv]
    exact (h.markDegree_riseDart_mem hG hu hr hud).1
  · exact (h.trueMark_branches hG hcol hfalse htriv hnone).1 d hk h0

/-- **The branches**: none without arcs in the lakes, else four vertices, or six with a mark
crossed inside. -/
theorem ncard_branches :
    {d | IsCapLake s A col d ∧ h.opened.mark d = true ∧ h.opened.markDegree d = 3}.ncard =
      if P.lakeEnds A = 0 then 0 else if P.innerMarks A = 0 then 12 else 18 := by
  classical
  let base : Point P.count → Fin (C.cut P).size := fun a => cutEquiv P (.along (P.riseBase s a))
  let top : Point P.count → Fin (C.cut P).size := fun a => P.riseDart s (P.riseBase s a)
  let K : Fin (C.cut P).size → Type := fun w =>
    {e : Fin (C.cut P).size // h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
      h.opened.vertexSetoid w e}
  let J := {a // P.IsRiseEnd s A a}
  let J' := {a // A a ∧ C.kind a.1 = .lake ∧ P.IsRim A a}
  let T := {d : Fin (C.cut P).size // (C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true ∧
    h.opened.mark d = true ∧ h.opened.markDegree d = 3}
  have hJ' : ∀ a : J', P.IsRiseEnd s A a.1 := fun a => ⟨a.2.1, a.2.2.1, Or.inl a.2.2.2⟩
  have hbase : ∀ a : J, A (P.riseBase s a.1) ∧ s (P.riseBase s a.1) = false ∧
      h.opened.markDegree (base a.1) = 3 := fun a => by
    obtain ⟨h₁, h₂, h₃⟩ := h.riseBase_spec a.2.1
    exact ⟨h₁, h₂, (h.markDegree_along_mem hG h₁ h₂).2.2 ⟨_, a.2, Setoid.symm' _ h₃⟩⟩
  have htop : ∀ a : J', A (P.riseBase s a.1) ∧ P.IsRim A (P.riseBase s a.1) ∧
      s (P.riseBase s a.1) = false ∧ h.opened.markDegree (top a.1) = 3 := fun a => by
    obtain ⟨h₁, h₂, h₃⟩ := h.riseBase_spec a.2.1
    have hr := (h.isRim_iff_of_corner h₃).1 a.2.2.2
    exact ⟨h₁, hr, h₂,
      (h.markDegree_riseDart_mem hG h₁ hr h₂).2.2 ⟨_, hJ' a, Setoid.symm' _ h₃⟩⟩
  let S := {d : Fin (C.cut P).size //
    IsCapLake s A col d ∧ h.opened.mark d = true ∧ h.opened.markDegree d = 3}
  let φ : ((Σ a : J, K (base a.1)) ⊕ (Σ a : J', K (top a.1))) ⊕ T → S := fun z => match z with
    | .inl (.inl ⟨a, e⟩) => ⟨e.1, h.isCapLake_of_upper hG hcol hfalse (hbase a).1 (hbase a).2.1
        e.2.1 e.2.2.2, e.2.2.1, (markDegree_eq_of_vertexSetoid e.2.2.2).symm.trans (hbase a).2.2⟩
    | .inl (.inr ⟨a, e⟩) => ⟨e.1, h.isCapLake_of_top hG hcol hfalse (htop a).1 (htop a).2.1
        (htop a).2.2.1 e.2.1 e.2.2.2, e.2.2.1,
        (markDegree_eq_of_vertexSetoid e.2.2.2).symm.trans (htop a).2.2.2⟩
    | .inr d => ⟨d.1, Or.inr (Or.inr ⟨d.2.1, d.1, Perm.SameCycle.refl _ _,
        Or.inr ⟨0, d.2.2.1⟩⟩), d.2.2.2⟩
  have hcross : ∀ (a : J) (a' : J'), ¬ h.opened.vertexSetoid (base a.1) (top a'.1) := fun a a' e =>
    h.not_vertexSetoid_riseDart_along (htop a').1 (htop a').2.1 (htop a').2.2.1 (hbase a).2.1
      (Setoid.symm' _ e)
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ((⟨a, e⟩ | ⟨a, e⟩) | d) ((⟨a', e'⟩ | ⟨a', e'⟩) | d') heq <;>
        have hval := congrArg (fun z : S => z.1) heq <;> simp only [φ] at hval
      · obtain rfl : a = a' := Subtype.ext (h.eq_of_corner_riseBase hG a.2 a'.2
          ((h.vertexSetoid_along_iff (hbase a).1 (hbase a).2.1 (hbase a').2.1).1
            (Setoid.trans' _ e.2.2.2 (hval ▸ Setoid.symm' _ e'.2.2.2))))
        obtain rfl : e = e' := Subtype.ext hval
        rfl
      · exact absurd (Setoid.trans' _ e.2.2.2 (hval ▸ Setoid.symm' _ e'.2.2.2)) (hcross a a')
      · obtain ⟨w, -, hw⟩ := h.exists_false_upper hfalse (hbase a).1 (hbase a).2.1
        exact absurd (hval ▸ e.2.2.2) (h.apart_false_true hG hcol ⟨w, hw⟩ d'.2.1 d'.2.2.1)
      · exact absurd (Setoid.trans' _ e'.2.2.2 (hval ▸ Setoid.symm' _ e.2.2.2)) (hcross a' a)
      · obtain rfl : a = a' := Subtype.ext (h.eq_of_corner_riseBase hG (hJ' a) (hJ' a')
          ((h.vertexSetoid_riseDart_riseDart_iff (htop a).1 (htop a).2.1 (htop a).2.2.1 (htop a').1
            (htop a').2.2.1).1 (Setoid.trans' _ e.2.2.2 (hval ▸ Setoid.symm' _ e'.2.2.2))))
        obtain rfl : e = e' := Subtype.ext hval
        rfl
      · obtain ⟨w, -, hw⟩ := h.exists_false_top hcol hfalse (htop a).1 (htop a).2.1 (htop a).2.2.1
        exact absurd (hval ▸ e.2.2.2) (h.apart_false_true hG hcol ⟨w, hw⟩ d'.2.1 d'.2.2.1)
      · obtain ⟨w, -, hw⟩ := h.exists_false_upper hfalse (hbase a').1 (hbase a').2.1
        exact absurd (hval ▸ e'.2.2.2) (h.apart_false_true hG hcol ⟨w, hw⟩ d.2.1 d.2.2.1)
      · obtain ⟨w, -, hw⟩ :=
          h.exists_false_top hcol hfalse (htop a').1 (htop a').2.1 (htop a').2.2.1
        exact absurd (hval ▸ e'.2.2.2) (h.apart_false_true hG hcol ⟨w, hw⟩ d.2.1 d.2.2.1)
      · obtain rfl : d = d' := Subtype.ext hval
        rfl
    · rintro ⟨d, hd, hm, h3⟩
      have hk := h.kind_of_isCapLake hd
      rcases h.exists_tail_of_isCapLake hcol hfalse hd with
        ⟨u, hu, hud, hv⟩ | ⟨u, hu, hr, hud, hv⟩ | ⟨hk', h0⟩
      · obtain ⟨a, ha, hua⟩ := (h.markDegree_along_mem hG hu hud).2.1
          ((markDegree_eq_of_vertexSetoid hv).trans h3)
        exact ⟨.inl (.inl ⟨⟨a, ha⟩, d, hk, hm, Setoid.trans' _
          ((h.vertexSetoid_along_iff (hbase ⟨a, ha⟩).1 (hbase ⟨a, ha⟩).2.1 hud).2
            (Setoid.trans' _ (Setoid.symm' _ (h.riseBase_spec ha.1).2.2)
              (Setoid.symm' _ hua))) hv⟩), rfl⟩
      · obtain ⟨a, ha, hua⟩ := (h.markDegree_riseDart_mem hG hu hr hud).2.1
          ((markDegree_eq_of_vertexSetoid hv).trans h3)
        let a' : J' := ⟨a, ha.1, ha.2.1, (h.isRim_iff_of_corner hua).1 hr⟩
        have hiff := (h.vertexSetoid_riseDart_riseDart_iff (htop a').1 (htop a').2.1 (htop a').2.2.1
          hu hud).2 (Setoid.trans' _ (Setoid.symm' _ (h.riseBase_spec ha.1).2.2)
            (Setoid.symm' _ hua))
        exact ⟨.inl (.inr ⟨a', d, hk, hm, Setoid.trans' _ hiff hv⟩), rfl⟩
      · exact ⟨.inr ⟨d, hk', h0, hm, h3⟩, rfl⟩
  have hK : ∀ w, Nat.card (K w) = h.opened.markDegree w := fun w => Nat.card_coe_set_eq _
  have : ∀ w, Finite (K w) := fun w => Subtype.finite
  have hT : Nat.card T = if P.lakeEnds A + P.innerMarks A = 3 then 3 else 0 :=
    (h.trueMark_branches hG hcol hfalse htriv hnone).2
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite J'
  rw [← Nat.card_coe_set_eq]
  change Nat.card S = _
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_sigma,
    Finset.sum_congr rfl fun a _ => (hK _).trans (hbase a).2.2,
    Finset.sum_congr rfl fun a _ => (hK _).trans (htop a).2.2.2, hT]
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [show Nat.card J = _ from h.card_isRiseEnd, show Nat.card J' = P.lakeEnds A from rfl]
  have hle := h.disc.crossings_le
  rcases lakeEnds_eq_zero_or_two h.disc.arc h.disc.crossings_le with hl | hl
  · have him := h.innerMarks_eq_zero_of_lakeEnds_eq_zero hl
    simp [hl, him]
  · rw [hl] at hle ⊢
    split_ifs <;> omega

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

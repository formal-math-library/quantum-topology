/-
The band disc of a layer.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BandDiscPartner

/-!
# The band disc of a layer

A curve at the frontier of a band disc with a parallel gap above it can be taken out: the part of
the band disc beyond it that is left round another curve is a band disc again. So among the band
discs with a point without a parallel sheet above, one with fewest points has no parallel gap above
its frontier. This is the band disc of a layer, whose group meets no class above the rest of the
surface.

## Main results

* `Pattern.IsBandDisc.exists_smaller`: a curve at the frontier is taken out.
* `Pattern.IsBandDisc.exists_layer`: the band disc of a layer.
* `Pattern.IsBestSurface.exists_layer`: it exists in a best surface with such a band disc.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- A flag of a part at a side to the rest, round whose point the band disc has boundary. -/
private def IsCutSide (P : C.Pattern) (A B : Point P.count → Prop) (y : Point P.count) : Prop :=
  B y ∧ A (P.gluePoint y) ∧ ¬ B (P.gluePoint y) ∧
    ∃ z, A z ∧ (¬ A (P.gluePoint z) ∨ P.gluePoint z = z) ∧
      Relation.EqvGen (IsRoundStep P A) y z

/-- A part of the curves of a band disc and the rest, both connected. -/
private structure IsSplit (P : C.Pattern) (A B : Point P.count → Prop) (f : Point P.count) :
    Prop where
  sub : ∀ p, B p → A p
  arc : ∀ p, B (P.arc p) ↔ B p
  flip : ∀ p, B (P.flipPoint p) ↔ B p
  nonempty : ∃ p, B p
  frontier : P.IsFrontier A f
  notMem : ¬ B f
  connected : ∀ p q, B p → B q → Relation.EqvGen (P.IsPieceStep B) p q
  rest : ∀ p q, A p ∧ ¬ B p → A q ∧ ¬ B q →
    Relation.EqvGen (P.IsPieceStep fun x => A x ∧ ¬ B x) p q

/-- A new lake end of a part goes round its point to one cut side, off the rim of the band disc. -/
private theorem exists_cutSide {B : Point P.count → Prop} {f : Point P.count}
    (hB : IsSplit P A B f) {x : Point P.count} (hxB : B x) (hxk : C.kind x.1 = .lake)
    (hxr : P.IsRim B x) (hxA : ¬ P.IsRim A x) :
    ∃ y, IsCutSide P A B y ∧ ¬ P.IsRim A y ∧
      Relation.EqvGen (IsRoundStep P B) x y ∧
      ∀ u, Relation.EqvGen (IsRoundStep P B) x u →
        (¬ B (P.gluePoint u) ∨ P.gluePoint u = u) → u = x ∨ u = y := by
  have hxin : P.IsInner A x := (isInner_or_isRim (hB.sub x hxB)).resolve_right hxA
  have hxg : P.gluePoint x = x := P.gluePoint_eq_self (by rw [hxk]; decide)
  obtain ⟨y, hyB, -, -, hxy, huniq⟩ := exists_partner hB.flip hxB (.inr hxg)
  have hc := circleSetoid_of_roundStep hxy
  have hin' : P.IsInner A y := fun w hw => hxin w (Setoid.trans' _ hc hw)
  refine ⟨y, ⟨hyB, hin' _ (circleSetoid_right _ _ _), fun hg => ?_, x, hB.sub x hxB,
    .inr hxg, (roundStep_of_isInner hxin hc).symm _ _⟩, hin'.not_isRim, hxy, huniq⟩
  -- otherwise the point is inside the part
  let R : Setoid (Point P.count) := Relation.EqvGen.setoid (IsRoundStep P B)
  let T : Point P.count → Prop := fun u => R x u ∧ B u
  have hfT : ∀ u, T u → T (P.flipPoint u) := fun u hu =>
    ⟨R.trans' hu.1 (.rel _ _ ⟨hu.2, (hB.flip u).2 hu.2, .inl rfl⟩), (hB.flip u).2 hu.2⟩
  have hgT : ∀ u, T u → T (P.gluePoint u) := fun u hu => by
    by_cases hug : B (P.gluePoint u)
    · exact ⟨R.trans' hu.1 (.rel _ _ ⟨hu.2, hug, .inr rfl⟩), hug⟩
    · rcases huniq u hu.1 (.inl hug) with rfl | rfl
      · rwa [hxg]
      · exact absurd hg hug
  obtain ⟨v, hv, hvB⟩ := hxr.2
  exact hvB ((Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun u => propext ⟨hfT u, fun h => P.flipPoint_flipPoint u ▸ hfT _ h⟩)
    (fun u => propext ⟨hgT u, fun h => P.gluePoint_gluePoint u ▸ hgT _ h⟩) hv)).1
    ⟨R.refl' x, hxB⟩).2

/-- No three sides of a part are cut sides. -/
private theorem not_three_cutSides (h : P.IsBandDisc s A) {B : Point P.count → Prop}
    {f : Point P.count} (hB : IsSplit P A B f) {y₁ y₂ y₃ : Point P.count} (h₁₂ : y₁ ≠ y₂)
    (h₁₃ : y₁ ≠ y₃) (h₂₃ : y₂ ≠ y₃) (h₁ : IsCutSide P A B y₁) (h₂ : IsCutSide P A B y₂)
    (h₃ : IsCutSide P A B y₃) : False := by
  obtain ⟨p₀, hp₀⟩ := hB.nonempty
  obtain ⟨-, hT⟩ := h.openEuler_split hB.sub hB.arc hB.flip hp₀ ⟨hB.frontier.1, hB.notMem⟩
    hB.connected hB.rest ⟨f, hB.frontier.1, hB.notMem, .inl hB.frontier.2⟩
  refine hT ![y₁, y₂, y₃] ?_ fun i => ?_
  · intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd e h₁₂ | exact absurd e h₁₃ | exact absurd e h₂₃
      | exact absurd e.symm h₁₂ | exact absurd e.symm h₁₃ | exact absurd e.symm h₂₃
  · fin_cases i
    exacts [h₁, h₂, h₃]

/-- A part with two cut sides has not all lake ends of the band disc. -/
private theorem false_of_two_cutSides (h : P.IsBandDisc s A) {B : Point P.count → Prop}
    {f : Point P.count} (hB : IsSplit P A B f)
    (hLB' : ∀ p, A p → C.kind p.1 = .lake → P.IsRim A p → B p) {L : Finset (Point P.count)}
    (hLne : L.Nonempty) (hL : ∀ r ∈ L, A r ∧ C.kind r.1 = .lake ∧ P.IsRim A r)
    {y₁ y₂ : Point P.count} (hy₁ : IsCutSide P A B y₁) (hy₂ : IsCutSide P A B y₂)
    (h₁₂ : y₁ ≠ y₂) (hy₁A : ¬ P.IsRim A y₁) (hy₂A : ¬ P.IsRim A y₂) : False := by
  obtain ⟨p₀, hp₀⟩ := hB.nonempty
  have hstays : ∀ {x}, C.kind x.1 = .lake → P.gluePoint x = x := fun hx =>
    P.gluePoint_eq_self (by rw [hx]; decide)
  -- the rest is a disc too, and its boundary goes along the middle of the arc alone
  obtain ⟨r, hr⟩ := hLne
  replace hr := hL r hr
  let U : Point P.count → Prop := fun q => A q ∧ ¬ B q
  have hUarc : ∀ q, U (P.arc q) ↔ U q := fun q => and_congr (h.arc q) (not_congr (hB.arc q))
  have hUflip : ∀ q, U (P.flipPoint q) ↔ U q :=
    fun q => and_congr (h.flip q) (not_congr (hB.flip q))
  have hUB : (fun x => A x ∧ ¬ U x) = B := funext fun x => propext
    ⟨fun e => by_contra fun hn => e.2 ⟨e.1, hn⟩, fun e => ⟨hB.sub x e, fun hu => hu.2 e⟩⟩
  obtain ⟨honeU, -⟩ := h.openEuler_split (S := U) (fun q hq => hq.1) hUarc hUflip
    ⟨hB.frontier.1, hB.notMem⟩ ⟨hB.sub p₀ hp₀, fun e => e.2 hp₀⟩ hB.rest
    (fun p q hp hq => by
      rw [hUB]
      exact hB.connected p q ((congrFun hUB p) ▸ hp) ((congrFun hUB q) ▸ hq))
    ⟨r, hr.1, fun e => e.2 (hLB' r hr.1 hr.2.1 hr.2.2), .inr (hstays hr.2.1)⟩
  let W : Point P.count → Prop := fun q => U q ∧ (C.kind q.1 = .lake ∨ B (P.gluePoint q))
  have hWpoint : ∀ q, W q → ∃ q', W q' ∧ q' ≠ q ∧ Relation.EqvGen (IsRoundStep P U) q q' := by
    intro q hq
    obtain ⟨q', hq'U, hq'b, hne, hqq', -⟩ := exists_partner hUflip hq.1
      (hq.2.elim (fun hk => .inr (hstays hk)) fun hB' => .inl fun e => e.2 hB')
    refine ⟨q', ⟨hq'U, or_iff_not_imp_left.2 fun hk' => ?_⟩, hne, hqq'⟩
    by_contra hnB
    -- the other end is at the frontier of the band disc
    have hkg : C.kind q'.1 = .glued := by
      cases hk'' : C.kind q'.1 with
      | glued => rfl
      | lake => exact absurd hk'' hk'
      | cap => exact absurd q'.2.2 (by simp [P.count_eq_zero_of_cap _ hk''])
    have hoff : ¬ A (P.gluePoint q') := hq'b.elim (fun e hA => e ⟨hA, hnB⟩)
      fun e => absurd (by rw [← P.fst_gluePoint, e]) ((C.glue_ne_iff q'.1).2 hkg)
    have hrimq : P.IsRim A q := ⟨⟨q, Setoid.refl' _ q, hq.1.1⟩, P.gluePoint q',
      Setoid.trans' _ (circleSetoid_of_roundStep hqq') (circleSetoid_right _ _ q'), hoff⟩
    rcases hq.2 with hk | hB'
    · exact hq.1.2 (hLB' q hq.1.1 hk hrimq)
    -- a third side at the boundary
    have h₃ : IsCutSide P A B (P.gluePoint q) := ⟨hB', by rw [P.gluePoint_gluePoint]; exact hq.1.1,
      by rw [P.gluePoint_gluePoint]; exact hq.1.2, q', hq'U.1, .inl hoff,
      .trans _ _ _ (.rel _ _ ⟨hB.sub _ hB', hq.1.1, .inr (P.gluePoint_gluePoint q).symm⟩)
        (hqq'.mono fun a b e => ⟨e.1.1, e.2.1.1, e.2.2⟩)⟩
    have hx : ∀ {y}, ¬ P.IsRim A y → y ≠ P.gluePoint q := fun hy e =>
      hy (e ▸ (isRim_congr (circleSetoid_right _ _ q)).1 hrimq)
    exact not_three_cutSides h hB h₁₂ (hx hy₁A) (hx hy₂A) hy₁ hy₂ h₃
  obtain ⟨hyB, hyA, hyU, -⟩ := hy₁
  have hWf : W f := boundary_subset_of_closed hUarc hUflip hB.rest honeU (S := W)
    (fun q hq => ⟨hq.1, hq.2.elim (fun hk => .inr (hstays hk)) fun hB' => .inl fun e => e.2 hB'⟩)
    (fun q hq => ⟨(hUarc q).2 hq.1, hq.2.imp (fun hk => by rwa [P.kind_arc]) fun hB' => by
      rw [← P.arc_gluePoint]
      exact (hB.arc _).2 hB'⟩)
    hWpoint (p := P.gluePoint y₁) ⟨⟨hyA, hyU⟩, .inr (by rwa [P.gluePoint_gluePoint])⟩
    ⟨hB.frontier.1, hB.notMem⟩ (.inl fun e => hB.frontier.2 e.1)
  rcases hWf.2 with hk | hB'
  · rw [hB.frontier.kind_eq] at hk
    cases hk
  · exact hB.frontier.2 (hB.sub _ hB')

/-- A part crosses the lakes and marks few times, as the band disc does. -/
private theorem crossings_le_of_isSplit (h : P.IsBandDisc s A) {B : Point P.count → Prop}
    {f : Point P.count} (hB : IsSplit P A B f) : P.lakeEnds B + P.innerMarks B ≤ 3 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hB.nonempty
  let L : Finset (Point P.count) :=
    Finset.univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p
  let LB : Finset (Point P.count) :=
    Finset.univ.filter fun p => B p ∧ C.kind p.1 = .lake ∧ P.IsRim B p
  have hL : P.lakeEnds A = L.card := by
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hLB : P.lakeEnds B = LB.card := by
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmarks : P.innerMarks B ≤ P.innerMarks A := Nat.div_le_div_right
    (Nat.card_le_card_of_injective
      (fun p => ⟨p.1, hB.sub p.1 p.2.1, p.2.2.1, p.2.2.2.1,
        fun q hq => hB.sub q (p.2.2.2.2 q hq)⟩)
      fun a b e => Subtype.ext (Subtype.mk.inj e :))
  have hfew := h.crossings_le
  rcases lakeEnds_eq_zero_or_two h.arc h.crossings_le with h0 | h2
  · have : LB = ∅ := Finset.filter_eq_empty_iff.2 fun p _ hp =>
      kind_ne_lake_of_lakeEnds_lt h.arc h.flip h.connected h.exists_frontier h.openEuler_eq
        h.crossings_le (by omega) (hB.sub p hp.1) hp.2.1
    rw [hLB, this, Finset.card_empty]
    omega
  suffices LB.card ≤ 2 by omega
  by_contra hbig
  -- more lake ends need two new ones and both old ones
  have hstays : ∀ {x}, C.kind x.1 = .lake → P.gluePoint x = x := fun hx =>
    P.gluePoint_eq_self (by rw [hx]; decide)
  let N : Finset (Point P.count) := LB.filter fun p => ¬ P.IsRim A p
  have hnew : ∀ x ∈ N, ∃ y, IsCutSide P A B y ∧ ¬ P.IsRim A y ∧
      Relation.EqvGen (IsRoundStep P B) x y ∧
      ∀ u, Relation.EqvGen (IsRoundStep P B) x u →
        (¬ B (P.gluePoint u) ∨ P.gluePoint u = u) → u = x ∨ u = y := fun x hx => by
    simp only [N, LB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact exists_cutSide hB hx.1.1 hx.1.2.1 hx.1.2.2 hx.2
  choose! side hside hsideA hxside huniq using hnew
  have hboundary : ∀ x ∈ N, ¬ B (P.gluePoint x) ∨ P.gluePoint x = x := fun x hx => by
    simp only [N, LB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact .inr (hstays hx.1.2.1)
  have hinj : ∀ x ∈ N, ∀ x' ∈ N, side x = side x' → x = x' := by
    intro x hx x' hx' e
    have hb : ¬ B (P.gluePoint (side x)) ∨ P.gluePoint (side x) = side x :=
      .inl (hside x hx).2.2.1
    refine ((huniq x hx x' ?_ (hboundary x' hx')).resolve_right fun e' => ?_).symm
    · exact .trans _ _ _ (hxside x hx) (e ▸ (hxside x' hx').symm _ _)
    · simp only [N, LB, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact (hside x hx).2.2.1 (e' ▸ (hstays hx'.1.2.1).symm ▸ hx'.1.1)
  have hN2 : N.card ≤ 2 := by
    by_contra h3
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.1 (not_le.1 h3)
    exact not_three_cutSides h hB (mt (hinj x₁ hx₁ x₂ hx₂) h₁₂) (mt (hinj x₁ hx₁ x₃ hx₃) h₁₃)
      (mt (hinj x₂ hx₂ x₃ hx₃) h₂₃) (hside _ hx₁) (hside _ hx₂) (hside _ hx₃)
  have hold : (LB.filter fun p => P.IsRim A p) ⊆ L := fun p hp => by
    simp only [LB, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hB.sub p hp.1.1, hp.1.2.1, hp.2⟩
  have heven : LB.card % 2 = 0 := Nat.even_iff.1 (by
    have := even_card_rim_lake (P := P) (S := B) hB.arc
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this)
  have hold2 := Finset.card_le_card hold
  have hsum := Finset.card_filter_add_card_filter_not (s := LB) fun p => P.IsRim A p
  change _ + N.card = _ at hsum
  have hall : (LB.filter fun p => P.IsRim A p) = L :=
    Finset.eq_of_subset_of_card_le hold (by omega)
  obtain ⟨x₁, x₂, hx₁₂, hNeq⟩ := Finset.card_eq_two.1 (show N.card = 2 by omega)
  have h₁ : x₁ ∈ N := by simp [hNeq]
  have h₂ : x₂ ∈ N := by simp [hNeq]
  have hLB' : ∀ p, A p → C.kind p.1 = .lake → P.IsRim A p → B p := fun p hp hk hr => by
    have : p ∈ LB.filter fun p => P.IsRim A p := by
      rw [hall]
      simp [L, hp, hk, hr]
    simp only [LB, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1.1
  exact false_of_two_cutSides h hB hLB' (L := L) (Finset.card_pos.1 (by omega))
    (fun r hr => by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr)
    (hside _ h₁) (hside _ h₂) (mt (hinj x₁ h₁ x₂ h₂) hx₁₂) (hsideA _ h₁) (hsideA _ h₂)

/-- Two sheets at one gap are seen at one gap all round an inner point. -/
private theorem facing_roundPoint (hs : P.IsCoorientation s) {p q u : Point P.count} (hne : q ≠ p)
    (hq : P.IsInner A q) (he : P.upperGap s q = P.upperGap s p)
    (hu : circleSetoid P.flipPoint P.gluePoint p u) :
    ∃ b, A b ∧ b ≠ u ∧ P.upperGap s b = P.upperGap s u := by
  let T : Point P.count → Prop := fun u =>
    ∃ b, P.IsInner A b ∧ b ≠ u ∧ P.upperGap s b = P.upperGap s u
  have hf : ∀ a, T a → T (P.flipPoint a) := by
    rintro a ⟨b, hb, hne', e⟩
    refine ⟨P.flipPoint b, fun w hw => hb w (Setoid.trans' _ (circleSetoid_left _ _ b) hw),
      fun e' => hne' (P.flipPoint.injective e'), ?_⟩
    rw [upperGap_flipPoint hs, upperGap_flipPoint hs, e]
  have hg : ∀ a, T a → T (P.gluePoint a) := by
    rintro a ⟨b, hb, hne', e⟩
    have hd : C.kind b.1 = C.kind a.1 := by
      rw [← kind_upperGap (s := s) b, e, kind_upperGap]
    refine ⟨P.gluePoint b, fun w hw => hb w (Setoid.trans' _ (circleSetoid_right _ _ b) hw),
      fun e' => hne' (P.gluePoint.injective e'), ?_⟩
    by_cases hk : C.kind a.1 = .glued
    · rw [upperGap_gluePoint hs (by rwa [hd]), upperGap_gluePoint hs hk, e]
    · rw [P.gluePoint_eq_self hk, P.gluePoint_eq_self (by rwa [hd]), e]
  obtain ⟨b, hb, h⟩ := (Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun a => propext ⟨hf a, fun h => P.flipPoint_flipPoint a ▸ hf _ h⟩)
    (fun a => propext ⟨hg a, fun h => P.gluePoint_gluePoint a ▸ hg _ h⟩) hu)).1 ⟨q, hq, hne, he⟩
  exact ⟨b, hb b (Setoid.refl' _ b), h⟩

/-- The class of piece steps within a set is connected. -/
private theorem eqvGen_within_class {A' : Point P.count → Prop} {p₀ p q : Point P.count}
    (hp : Relation.EqvGen (P.IsPieceStep A') p₀ p) (hq : Relation.EqvGen (P.IsPieceStep A') p₀ q) :
    Relation.EqvGen (P.IsPieceStep (Relation.EqvGen (P.IsPieceStep A') p₀)) p q := by
  let B : Point P.count → Prop := Relation.EqvGen (P.IsPieceStep A') p₀
  suffices ∀ a b, Relation.EqvGen (P.IsPieceStep A') a b → B a →
      B b ∧ Relation.EqvGen (P.IsPieceStep B) a b from
    (this p q ((Relation.EqvGen.symm _ _ hp).trans _ _ _ hq) hp).2
  intro a b hab
  suffices (B a → B b ∧ Relation.EqvGen (P.IsPieceStep B) a b) ∧
      (B b → B a ∧ Relation.EqvGen (P.IsPieceStep B) b a) from this.1
  induction hab with
  | rel a b e =>
    exact ⟨fun ha => ⟨ha.trans _ _ _ (.rel _ _ e),
        .rel _ _ ⟨ha, ha.trans _ _ _ (.rel _ _ e), e.2.2⟩⟩,
      fun hb => ⟨hb.trans _ _ _ (.symm _ _ (.rel _ _ e)),
        .symm _ _ (.rel _ _ ⟨hb.trans _ _ _ (.symm _ _ (.rel _ _ e)), hb, e.2.2⟩)⟩⟩
  | refl a => exact ⟨fun ha => ⟨ha, .refl a⟩, fun ha => ⟨ha, .refl a⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨fun ha => ⟨(ih'.1 (ih.1 ha).1).1, (ih.1 ha).2.trans _ _ _ (ih'.1 (ih.1 ha).1).2⟩,
      fun hc => ⟨(ih.2 (ih'.2 hc).1).1, (ih'.2 hc).2.trans _ _ _ (ih.2 (ih'.2 hc).1).2⟩⟩

/-- What a class leaves of a band disc is connected round the curve taken out. -/
private theorem eqvGen_rest (h : P.IsBandDisc s A) {B : Point P.count → Prop}
    {f : Point P.count} (hf : P.IsFrontier A f) (hBarc' : ∀ q, B q → B (P.arc q))
    (hBflip' : ∀ q, B q → B (P.flipPoint q)) (hoff : ∀ u, P.SameCurve f u → ¬ B u)
    (hexit : ∀ q, B q → A (P.gluePoint q) → ¬ B (P.gluePoint q) → P.SameCurve f (P.gluePoint q)) :
    ∀ p q, A p ∧ ¬ B p → A q ∧ ¬ B q →
      Relation.EqvGen (P.IsPieceStep fun x => A x ∧ ¬ B x) p q := by
  have hfA : ∀ {u}, P.SameCurve f u → A u := fun hu => (h.sameCurve_iff hu).1 hf.1
  let U : Point P.count → Prop := fun q => A q ∧ ¬ B q
  have hcU : ∀ {u}, P.SameCurve f u → U u := fun hu => ⟨hfA hu, hoff _ hu⟩
  have hcurve : ∀ {u}, P.SameCurve f u → Relation.EqvGen (P.IsPieceStep U) f u := fun {u} hu => by
    let T : Point P.count → Prop := fun v =>
      P.SameCurve f v ∧ Relation.EqvGen (P.IsPieceStep U) f v
    have ha : ∀ v, T v → T (P.arc v) := fun v ⟨hv, e⟩ => ⟨hv.trans (P.sameCurve_arc v),
      e.trans _ _ _ (.rel _ _ ⟨hcU hv, hcU (hv.trans (P.sameCurve_arc v)), .inl rfl⟩)⟩
    have hfl : ∀ v, T v → T (P.flipPoint v) := fun v ⟨hv, e⟩ => ⟨hv.trans (P.sameCurve_flipPoint v),
      e.trans _ _ _ (.rel _ _ ⟨hcU hv, hcU (hv.trans (P.sameCurve_flipPoint v)), .inr (.inl rfl)⟩)⟩
    exact ((Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
      (fun v => propext ⟨ha v, fun h => P.arc_arc v ▸ ha _ h⟩)
      (fun v => propext ⟨hfl v, fun h => P.flipPoint_flipPoint v ▸ hfl _ h⟩) hu)).1
      ⟨SameCurve.refl f, .refl f⟩).2
  have hUf : ∀ q, U q → Relation.EqvGen (P.IsPieceStep U) q f := by
    let T : Point P.count → Prop := fun x =>
      A x ∧ (B x ∨ Relation.EqvGen (P.IsPieceStep U) x f)
    have hstep : ∀ a b, A a → A b → (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) →
        T a → T b := by
      intro a b ha hb e hT
      refine ⟨hb, or_iff_not_imp_left.2 fun hbB => ?_⟩
      by_cases haB : B a
      · rcases e with rfl | rfl | rfl
        · exact absurd (hBarc' a haB) hbB
        · exact absurd (hBflip' a haB) hbB
        · exact (hcurve (hexit a haB hb hbB)).symm _ _
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨⟨ha, haB⟩, ⟨hb, hbB⟩, e⟩)) (hT.2.resolve_left haB)
    have key : ∀ a b, Relation.EqvGen (P.IsPieceStep A) a b → (T a ↔ T b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨ha, hb, e⟩ := hab
        refine ⟨hstep a b ha hb e, hstep b a hb ha ?_⟩
        rcases e with rfl | rfl | rfl
        exacts [.inl (P.arc_arc a).symm, .inr (.inl (P.flipPoint_flipPoint a).symm),
          .inr (.inr (P.gluePoint_gluePoint a).symm)]
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun q hq =>
      (((key q f (h.connected q f hq.1 hf.1)).2 ⟨hf.1, .inr (.refl f)⟩).2).resolve_left hq.2
  exact fun p q hp hq => (hUf p hp).trans _ _ _ ((hUf q hq).symm _ _)

/-- The sheet above the rim of a class does not face the piece. -/
private theorem apart_of_exit (h : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    {B : Point P.count → Prop} {f : Point P.count} (hf : P.IsFrontier A f)
    (hfpar : ∀ u, P.SameCurve f u → P.IsParallelGap (P.upperGap s u)) (hBA : ∀ q, B q → A q)
    (hBflip' : ∀ q, B q → B (P.flipPoint q))
    (hexit : ∀ q, B q → A (P.gluePoint q) → ¬ B (P.gluePoint q) → P.SameCurve f (P.gluePoint q)) :
    ∀ p q, P.IsRim B p → B q → P.upperGap s p = P.upperGap s q → q = p := by
  intro p q hp hq he
  by_cases hrp : P.IsRim A p
  · exact h.apart p q hrp (hBA q hq) he
  obtain ⟨a, hpa, ha⟩ := hp.1
  have hinner : ∀ w, circleSetoid P.flipPoint P.gluePoint p w → A w := fun w hw => by_contra
    fun hn => hrp ⟨⟨a, hpa, hBA a ha⟩, w, hw, hn⟩
  have hpA := hinner p (Setoid.refl' _ p)
  rcases isInner_or_isRim (hBA q hq) with hiq | hrq
  swap
  · exact (h.apart q p hrq hpA he.symm).symm
  by_contra hqp
  -- the point meets the curve taken out
  obtain ⟨w, hw, hwf⟩ : ∃ w, circleSetoid P.flipPoint P.gluePoint p w ∧ P.SameCurve f w := by
    by_contra hno
    obtain ⟨v, hv, hvB⟩ := hp.2
    let T : Point P.count → Prop := fun u => circleSetoid P.flipPoint P.gluePoint p u ∧ B u
    have hfT : ∀ u, T u → T (P.flipPoint u) := fun u hu =>
      ⟨Setoid.trans' _ hu.1 (circleSetoid_left _ _ u), hBflip' u hu.2⟩
    have hgT : ∀ u, T u → T (P.gluePoint u) := fun u hu =>
      have hu' := Setoid.trans' _ hu.1 (circleSetoid_right _ _ u)
      ⟨hu', by_contra fun hn => hno ⟨_, hu', hexit u hu.2 (hinner _ hu') hn⟩⟩
    exact hvB ((Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
      (fun u => propext ⟨hfT u, fun h => P.flipPoint_flipPoint u ▸ hfT _ h⟩)
      (fun u => propext ⟨hgT u, fun h => P.gluePoint_gluePoint u ▸ hgT _ h⟩)
      (Setoid.trans' _ (Setoid.symm' _ hpa) hv))).1 ⟨hpa, ha⟩).2
  obtain ⟨b', hb', hbf, hbe'⟩ := facing_sameCurve hs h.arc h.flip hfpar hwf
    (facing_roundPoint hs hqp hiq he.symm hw)
  exact hbf (h.apart f b' hf.isRim hb' hbe'.symm)

/-- **A curve at the frontier with parallel gaps above is taken out**: round any other curve a
band disc is left. -/
theorem IsBandDisc.exists_smaller (h : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    {f p₀ : Point P.count} (hf : P.IsFrontier A f) (hpar : P.IsParallelGap (P.upperGap s f))
    (hp₀ : A p₀) (hne : ¬ P.SameCurve f p₀) :
    ∃ B, P.IsBandDisc s B ∧ B p₀ ∧ (∀ p, B p → A p) ∧ ¬ B f := by
  classical
  have hfpar : ∀ u, P.SameCurve f u → P.IsParallelGap (P.upperGap s u) := fun u hu =>
    isParallelGap_upperGap_of_sameCurve hs hu hpar
  let A' : Point P.count → Prop := fun p => A p ∧ ¬ P.SameCurve f p
  let B : Point P.count → Prop := fun q => Relation.EqvGen (P.IsPieceStep A') p₀ q
  have hBA' : ∀ q, B q → A' q := by
    suffices ∀ a b, Relation.EqvGen (P.IsPieceStep A') a b → (A' a ↔ A' b) from
      fun q hq => (this _ _ hq).1 ⟨hp₀, hne⟩
    intro a b hab
    induction hab with
    | rel a b e => exact iff_of_true e.1 e.2.1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hBA : ∀ q, B q → A q := fun q hq => (hBA' q hq).1
  have hBarc' : ∀ q, B q → B (P.arc q) := fun q hq => hq.trans _ _ _ (.rel _ _ ⟨hBA' q hq,
    ⟨(h.arc q).2 (hBA q hq), fun e => (hBA' q hq).2 (e.trans (P.sameCurve_arc q).symm)⟩, .inl rfl⟩)
  have hBflip' : ∀ q, B q → B (P.flipPoint q) := fun q hq => hq.trans _ _ _ (.rel _ _ ⟨hBA' q hq,
    ⟨(h.flip q).2 (hBA q hq), fun e => (hBA' q hq).2 (e.trans (P.sameCurve_flipPoint q).symm)⟩,
    .inr (.inl rfl)⟩)
  have hBarc : ∀ q, B (P.arc q) ↔ B q :=
    fun q => ⟨fun e => P.arc_arc q ▸ hBarc' _ e, hBarc' q⟩
  have hBflip : ∀ q, B (P.flipPoint q) ↔ B q :=
    fun q => ⟨fun e => P.flipPoint_flipPoint q ▸ hBflip' _ e, hBflip' q⟩
  -- the set is left across the curve taken out only
  have hexit : ∀ q, B q → A (P.gluePoint q) → ¬ B (P.gluePoint q) → P.SameCurve f (P.gluePoint q) :=
    fun q hq hA hn => by_contra fun hc =>
      hn (hq.trans _ _ _ (.rel _ _ ⟨hBA' q hq, ⟨hA, hc⟩, .inr (.inr rfl)⟩))
  have hBconn : ∀ p q, B p → B q → Relation.EqvGen (P.IsPieceStep B) p q :=
    fun p q => eqvGen_within_class
  have hfB : ¬ B f := fun e => (hBA' f e).2 (SameCurve.refl f)
  have hUconn := eqvGen_rest h hf hBarc' hBflip' (fun u hu e => (hBA' u e).2 hu) hexit
  have hsplit : IsSplit P A B f :=
    ⟨hBA, hBarc, hBflip, ⟨p₀, .refl p₀⟩, hf, hfB, hBconn, hUconn⟩
  obtain ⟨honeB, -⟩ := h.openEuler_split hBA hBarc hBflip (.refl p₀) ⟨hf.1, hfB⟩ hBconn hUconn
    ⟨f, hf.1, hfB, .inl hf.2⟩
  refine ⟨B, ⟨hBarc, hBflip, ?_, hBconn, honeB, ?_, ?_, crossings_le_of_isSplit h hsplit⟩,
    .refl p₀, hBA, hfB⟩
  · -- it has a frontier
    by_contra hno
    have hBglue : ∀ q, B q → B (P.gluePoint q) := fun q hq =>
      by_contra fun e => hno ⟨q, hq, e⟩
    have key : ∀ a b, Relation.EqvGen (P.IsPieceStep A) a b → (B a ↔ B b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨-, -, rfl | rfl | rfl⟩ := hab
        · exact (hBarc a).symm
        · exact (hBflip a).symm
        · exact ⟨hBglue a, fun e => P.gluePoint_gluePoint a ▸ hBglue _ e⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact hfB ((key p₀ f (h.connected p₀ f hp₀ hf.1)).1 (.refl p₀))
  · -- the strips
    intro p hp
    by_cases hA : A (P.gluePoint p)
    · have hk : C.kind (P.gluePoint p).1 = .glued := by
        rw [fst_gluePoint, C.kind_glue, hp.kind_eq]
      have hst := ((hfpar _ (hexit p hp.1 hA hp.2)).isStrip).glueGap
        (by rw [kind_upperGap]; exact hk)
      rwa [← upperGap_gluePoint hs hk, P.gluePoint_gluePoint] at hst
    · exact h.strip p ⟨hBA p hp.1, hA⟩
  · exact apart_of_exit h hs hf hfpar hBA hBflip' hexit

/-- **The band disc of a layer.** If each band disc with a point without a parallel sheet above
has parallel sheets of its sign above all points outside, then one of them has moreover no
parallel gap above its frontier. -/
theorem IsBandDisc.exists_layer (h : P.IsBandDisc s A) (hN : P.IsNormal) (hs : P.IsCoorientation s)
    (hp : ∃ p, A p ∧ ¬ P.HasParallelAbove s p)
    (hshift : ∀ B, P.IsBandDisc s B → (∃ p, B p ∧ ¬ P.HasParallelAbove s p) →
      ∀ p, ¬ B p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p) :
    ∃ B, P.IsBandDisc s B ∧ P.IsBallRim s B ∧ (∃ p, B p ∧ ¬ P.HasParallelAbove s p) ∧
      (∀ p, ¬ B p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p) ∧
      (∀ p, ¬ B p → P.IsParallelGap (P.upperGap s p)) ∧
      ∀ p, P.IsFrontier B p → ¬ P.IsParallelGap (P.upperGap s p) := by
  induction hn : Nat.card {p // A p} using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have hout := hshift A h hp
    by_cases hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p)
    · exact ⟨A, h, h.isBallRim_of_outside hs hout, hp, hout,
        fun p => h.isParallelGap_upperGap hN hs fun q hq => (hout q hq).1, hrim⟩
    push Not at hrim
    obtain ⟨f, hf, hpar⟩ := hrim
    obtain ⟨p₀, hp₀, hbad⟩ := hp
    obtain ⟨B, hB, hB₀, hBA, hBf⟩ := h.exists_smaller hs hf hpar hp₀ fun e =>
      hbad (hasParallelAbove_of_isParallelGap (isParallelGap_upperGap_of_sameCurve hs e hpar))
    refine ih _ ?_ hB ⟨p₀, hB₀, hbad⟩ rfl
    rw [← hn]
    change Nat.card ↥{p | B p} < Nat.card ↥{p | A p}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard ⟨hBA, fun e => hBf (e hf.1)⟩ (Set.toFinite _)

/-- **A best surface of a good stage with a band disc not parallel all over has the band disc of
a layer.** -/
theorem IsBestSurface.exists_layer (hP : P.IsBestSurface s) (hG : C.IsGoodStage)
    {t : Point P.count → Bool} (ht : P.IsCoorientation t) (hA : P.IsBandDisc t A)
    (hp : ∃ p, A p ∧ ¬ P.HasParallelAbove t p) :
    ∃ B, P.IsBandDisc t B ∧ P.IsBallRim t B ∧ (∃ p, B p ∧ ¬ P.HasParallelAbove t p) ∧
      (∀ p, ¬ B p → P.HasParallelAbove t p ∧ t (P.upperMate t p) = t p) ∧
      (∀ p, ¬ B p → P.IsParallelGap (P.upperGap t p)) ∧
      ∀ p, P.IsFrontier B p → ¬ P.IsParallelGap (P.upperGap t p) := by
  have hbest : P.IsBestSurface t := by
    rcases hP.coorientation.eq_or_eq_not ht hP.isLeast.isConnected with rfl | rfl
    exacts [hP, hP.not]
  exact hA.exists_layer hP.isNormal ht hp fun B hB ⟨p, hpB, hn⟩ =>
    (hbest.hasParallelAbove_or_of_isBandDisc hG hB).resolve_left fun hall => hn (hall p hpB)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

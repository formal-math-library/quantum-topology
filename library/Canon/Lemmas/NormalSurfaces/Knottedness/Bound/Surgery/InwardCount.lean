/-
The counts of the surgery at a set of inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleEuler

/-!
# Counting at the surgery at inward gaps

Each gap of the set has two sheets and each segment half the edge classes of its sheets, so the
Euler characteristic of the folded surface and the crossings left are known from the numbers of
gaps, strips and segments.

## Main results

* `PatternedComplex.Pattern.IsSurgeryGaps.four_mul_eulerChar_folded`: the folded surface.
* `PatternedComplex.Pattern.IsSurgeryGaps.two_mul_crossings_kept`: the crossings left.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern) (s : Point P.count → Bool)

variable {P s}

variable {K : Place P.count → Prop} (h : P.IsSurgeryGaps s K) (hs : P.IsCoorientation s)

namespace IsSurgeryGaps

include h hs

omit hs in
/-- Each gap of the set has two sheets. -/
theorem card_sheets (Q : Place P.count → Prop) :
    Nat.card {p : Point P.count // K (P.upperGap s p) ∧ Q (P.upperGap s p)} =
      2 * Nat.card {x : Place P.count // K x ∧ Q x} := by
  rw [mul_comm, ← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun p => (⟨P.upperGap s p.1, p.2⟩, s p.1)) ⟨?_, ?_⟩)
  · intro p q e
    have hg : P.upperGap s q.1 = P.upperGap s p.1 :=
      (congrArg (fun z : {x : Place P.count // K x ∧ Q x} × Bool => z.1.1) e).symm
    have hs' : s p.1 = s q.1 := congrArg Prod.snd e
    by_contra hne
    have hm := (upperMate_spec (h.inward _ p.2.1)).2.2.2.2.2 q.1 hg fun e' =>
      hne (Subtype.ext e'.symm)
    rw [hm, (upperMate_spec (h.inward _ p.2.1)).2.1] at hs'
    cases hb : s p.1 <;> rw [hb] at hs' <;> exact absurd hs' (by decide)
  · rintro ⟨⟨x, hx⟩, b⟩
    obtain ⟨u, v, -, -, hsu, hsv, hgu, hgv, -⟩ := (h.inward x hx.1).eq_or_eq
    cases b
    · exact ⟨⟨v, by rw [hgv]; exact hx⟩, Prod.ext (Subtype.ext hgv) hsv⟩
    · exact ⟨⟨u, by rw [hgu]; exact hx⟩, Prod.ext (Subtype.ext hgu) hsu⟩

/-- The segments of the set are half the edge classes of its sheets. -/
theorem numCircles_sheets :
    numCircles ((P.flipPoint).subtypePerm (p := fun p => K (P.upperGap s p))
        (h.mem_flipPoint_iff hs))
        ((P.gluePoint).subtypePerm (p := fun p => K (P.upperGap s p)) (h.mem_gluePoint_iff hs)) =
      2 * Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count))) := by
  classical
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  rw [numCircles, FlagMove.circleSetoid_subtypePerm (K := {p | K (P.upperGap s p)}),
    mul_comm, ← Fintype.card_bool, ← Nat.card_eq_fintype_card (α := Bool), ← Nat.card_prod]
  let τ : Point P.count → Bool := fun p => s p ^^ ε p.1
  have hτ : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker τ := circleSetoid_le
    (fun p => by
      show (s p ^^ ε p.1) = (s (P.flipPoint p) ^^ ε (P.flipPoint p).1)
      rw [hs.flip, fst_flipPoint, hεf]
      cases s p <;> cases ε p.1 <;> rfl)
    fun p => by
      show (s p ^^ ε p.1) = (s (P.gluePoint p) ^^ ε (P.gluePoint p).1)
      by_cases hk : C.kind p.1 = .glued
      · rw [hs.glue _ hk, fst_gluePoint, hεg _ ((C.glue_ne_iff _).2 hk)]
        cases s p <;> cases ε p.1 <;> rfl
      · rw [P.gluePoint_eq_self hk]
  have hgap : circleSetoid P.flipPoint P.gluePoint ≤ P.gapSetoid.comap (P.upperGap s) :=
    circleSetoid_le (fun p => by
      show P.gapSetoid (P.upperGap s p) (P.upperGap s (P.flipPoint p))
      rw [upperGap_flipPoint hs]
      exact Relation.EqvGen.rel _ _ (Or.inl rfl))
    fun p => by
      show P.gapSetoid (P.upperGap s p) (P.upperGap s (P.gluePoint p))
      by_cases hk : C.kind p.1 = .glued
      · rw [upperGap_gluePoint hs hk]
        exact Relation.EqvGen.rel _ _
          (Or.inr ⟨(C.glue_ne_iff _).2 (by rw [kind_upperGap, hk]), rfl⟩)
      · rw [P.gluePoint_eq_self hk]
  let f : Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
      (Subtype.val : {p // K (P.upperGap s p)} → Point P.count)) →
      Quotient (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count)) × Bool :=
    Quotient.lift (fun p => (Quotient.mk _ ⟨P.upperGap s p.1, p.2⟩, τ p.1)) fun p q e =>
      Prod.ext (Quotient.sound (hgap e)) (hτ e)
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro u v e
    induction u using Quotient.inductionOn with
    | _ p =>
    induction v using Quotient.inductionOn with
    | _ q =>
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    -- carry `p` along the segment to the gap of `q`
    let T : Place P.count → Prop := fun x => ∃ r, P.upperGap s r = x ∧
      circleSetoid P.flipPoint P.gluePoint p.1 r
    have hT : P.gapSetoid ≤ Setoid.ker T := Setoid.eqvGen_le fun x y hxy => by
      have hstep : ∀ {f : Perm (Point P.count)} {φ : Place P.count → Place P.count} {z},
          (∀ r, P.upperGap s r = z → P.upperGap s (f r) = φ z) →
          (∀ r, circleSetoid P.flipPoint P.gluePoint r (f r)) → T z → T (φ z) :=
        fun hf hf' ⟨r, hr, hr'⟩ => ⟨_, hf r hr, Setoid.trans' _ hr' (hf' r)⟩
      rcases hxy with rfl | ⟨hk, rfl⟩
      · have hu : ∀ z r, P.upperGap s r = z → P.upperGap s (P.flipPoint r) = P.flipGap z :=
          fun z r hr => by rw [upperGap_flipPoint hs, hr]
        exact propext ⟨hstep (hu x) (circleSetoid_left _ _), fun hy =>
          P.flipGap_flipGap x ▸ hstep (hu _) (circleSetoid_left _ _) hy⟩
      · have hk' : C.kind x.1 = .glued := (C.glue_ne_iff _).1 hk
        have hu : ∀ z r, C.kind z.1 = .glued → P.upperGap s r = z →
            P.upperGap s (P.gluePoint r) = P.glueGap z := fun z r hz hr => by
          rw [upperGap_gluePoint hs (by rw [← kind_upperGap (s := s), hr, hz]), hr]
        exact propext ⟨hstep (fun r => hu x r hk') (circleSetoid_right _ _), fun hy =>
          P.glueGap_glueGap x ▸
            hstep (fun r => hu _ r (by rw [fst_glueGap, C.kind_glue, hk'])) (circleSetoid_right _ _)
              hy⟩
    have e1' : (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count))
        ⟨P.upperGap s p.1, p.2⟩ ⟨P.upperGap s q.1, q.2⟩ := Quotient.exact e1
    obtain ⟨r, hr, hr'⟩ : T (P.upperGap s q.1) :=
      cast (hT e1') ⟨p.1, rfl, Setoid.refl' _ _⟩
    refine Quotient.sound ?_
    show circleSetoid P.flipPoint P.gluePoint p.1 q.1
    suffices r = q.1 by rwa [this] at hr'
    by_contra hne
    have hm := (upperMate_spec (h.inward _ q.2)).2.2.2.2.2 r hr hne
    have ht : τ r = τ q.1 := (hτ hr').symm.trans e2
    simp only [τ, hm, (upperMate_spec (h.inward _ q.2)).2.1,
      (upperMate_spec (h.inward _ q.2)).2.2.2.1] at ht
    cases hb : s q.1 <;> rw [hb] at ht <;> cases hc : ε q.1.1 <;> rw [hc] at ht <;>
      exact absurd ht (by decide)
  · rintro ⟨u, b⟩
    induction u using Quotient.inductionOn with
    | _ x =>
    obtain ⟨u, v, -, -, hsu, hsv, hgu, hgv, -⟩ := (h.inward x.1 x.2).eq_or_eq
    by_cases hb : τ u = b
    · exact ⟨Quotient.mk _ ⟨u, hgu ▸ x.2⟩, Prod.ext (congrArg (Quotient.mk _) (Subtype.ext hgu)) hb⟩
    · refine ⟨Quotient.mk _ ⟨v, hgv ▸ x.2⟩,
        Prod.ext (congrArg (Quotient.mk _) (Subtype.ext hgv)) ?_⟩
      have hvu : v.1 = u.1 := by
        rw [← show (P.upperGap s v).1 = v.1 by rw [upperGap_of_down hsv]; rfl, hgv,
          ← hgu, upperGap_of_up hsu]
        rfl
      show τ v = b
      simp only [τ, hsu, hsv, hvu] at hb ⊢
      revert hb
      cases ε u.1 <;> cases b <;> simp

/-- **The Euler characteristic of the folded surface**: eight less for each segment of the set,
two more for each gap at a strip and for each in a lake. -/
theorem four_mul_eulerChar_folded (hA : IsArcSystem P.arc) :
    4 * FlagSurface.eulerChar P.arc P.flipPoint (surgeryGlue h hs) +
        8 * Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : {x // K x} → Place P.count))) =
      4 * P.eulerChar + 2 * Nat.card {x : Place P.count // K x ∧ P.IsStrip x} +
        2 * Nat.card {x : Place P.count // K x ∧ C.kind x.1 ≠ .glued} := by
  classical
  have hF := h.isFolding_surgery hs hA
  set c := surgeryPair h
  set g := surgeryGlue h hs
  have hK : ∀ p, K (P.upperGap s p) ↔ c p ≠ p := fun p => by
    rw [ne_eq, surgeryPair_eq_self_iff, not_not]
  have hbK : ∀ p, P.flipPoint p ∈ {p | c p = p} ↔ p ∈ {p | c p = p} := hF.flip_kept
  have hgK : ∀ p, g p ∈ {p | c p = p} ↔ p ∈ {p | c p = p} := hF.glue_kept
  have hoK : ∀ p, P.gluePoint p ∈ {p | c p = p} ↔ p ∈ {p | c p = p} := fun p => by
    simp only [Set.mem_ofPred_eq, c, surgeryPair_eq_self_iff]
    exact not_congr (h.mem_gluePoint_iff hs p)
  -- the points round the edges
  have hsame : numCircles (P.flipPoint.subtypePerm hbK) (g.subtypePerm hgK) =
      numCircles (P.flipPoint.subtypePerm hbK) (P.gluePoint.subtypePerm hoK) := by
    congr 1
    funext p
    refine Subtype.ext ?_
    exact surgeryGlue_of_not h hs fun e => (hK p.1).1 e.1 p.2
  have hv : numCircles P.flipPoint P.gluePoint =
      numCircles (P.flipPoint.subtypePerm hbK) (P.gluePoint.subtypePerm hoK) +
        numCircles ((P.flipPoint).subtypePerm (p := fun p => K (P.upperGap s p))
          (h.mem_flipPoint_iff hs))
          ((P.gluePoint).subtypePerm (p := fun p => K (P.upperGap s p))
            (h.mem_gluePoint_iff hs)) := by
    rw [FlagMove.numCircles_eq_add hbK hoK]
    refine congrArg _ (numCircles_congr (Equiv.subtypeEquivRight fun p => (hK p).symm)
      (fun p => Subtype.ext rfl) fun p => Subtype.ext rfl)
  have hvF : numCircles P.flipPoint g =
      numCircles (P.flipPoint.subtypePerm hbK) (g.subtypePerm hgK) +
        numCircles hF.movedFlip hF.movedGlue :=
    FlagMove.numCircles_eq_add hbK hgK
  have hm := hF.four_mul_numCircles_paired
  -- the sides
  have hE := four_mul_numCircles hA.arc_arc (fun p => P.arc_ne p) hF.glue_glue hF.arc_glue
    hF.arc_ne_glue
  have hE0 := four_mul_numCircles hA.arc_arc (fun p => P.arc_ne p) P.gluePoint_gluePoint
    P.arc_gluePoint P.isBorderedSurface.ne₀₂
  -- counting sheets
  have hfix0 : Nat.card {p // P.gluePoint p = p} = Nat.card {p // g p = p} +
      Nat.card {p : Point P.count // K (P.upperGap s p) ∧
        (P.IsStrip (P.upperGap s p) ∧ C.kind (P.upperGap s p).1 ≠ .glued)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h1 h2 => ?_)]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, kind_upperGap]
      by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
      · have hne : g p ≠ p := fun e => (upperMate_spec (h.inward _ hp.1)).2.2.1
          ((surgeryGlue_of_fold h hs hp.1 hp.2).symm.trans e)
        refine ⟨fun e => Or.inr ⟨hp.1, hp.2, fun hk => ?_⟩,
          fun e => P.gluePoint_eq_self (e.resolve_left hne).2.2⟩
        exact (C.glue_ne_iff p.1).2 hk (by rw [← fst_gluePoint, e])
      · rw [surgeryGlue_of_not h hs hp]
        exact ⟨Or.inl, fun e => e.resolve_right fun e => hp ⟨e.1, e.2.1⟩⟩
    · exact (upperMate_spec (h.inward _ h2.1)).2.2.1
        ((surgeryGlue_of_fold h hs h2.1 h2.2.1).symm.trans h1)
  have hends : Nat.card {p // c p ≠ p ∧ (g p = p ∨ g p = c p)} =
      Nat.card {p : Point P.count // K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)} +
      Nat.card {p : Point P.count // K (P.upperGap s p) ∧
        (¬ P.IsStrip (P.upperGap s p) ∧ C.kind (P.upperGap s p).1 ≠ .glued)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h1 h2 => h2.2.1 h1.2)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, kind_upperGap,
      ← hK]
    by_cases hKp : K (P.upperGap s p)
    · by_cases hst : P.IsStrip (P.upperGap s p)
      · simp only [hKp, hst, true_and, true_or, iff_true]
        exact Or.inr ((surgeryGlue_eq_pair_iff h hs ((hK p).1 hKp)).2 hst)
      · simp only [hKp, hst, true_and, and_false, not_false_iff, false_or]
        rw [or_iff_left fun e => hst ((surgeryGlue_eq_pair_iff h hs ((hK p).1 hKp)).1 e),
          show g p = P.gluePoint p from surgeryGlue_of_not h hs fun e => hst e.2]
        exact ⟨fun e hk => (C.glue_ne_iff p.1).2 hk (by rw [← fst_gluePoint, e]),
          fun hk => P.gluePoint_eq_self hk⟩
    · simp [hKp]
  have hL : Nat.card {x : Place P.count // K x ∧ C.kind x.1 ≠ .glued} =
      Nat.card {x : Place P.count // K x ∧ (P.IsStrip x ∧ C.kind x.1 ≠ .glued)} +
        Nat.card {x : Place P.count // K x ∧ (¬ P.IsStrip x ∧ C.kind x.1 ≠ .glued)} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h1 h2 => h2.2.1 h1.2.1)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hst : P.IsStrip x <;> simp [hst]
  rw [h.numCircles_sheets hs] at hv
  rw [h.card_sheets P.IsStrip, h.card_sheets fun x => ¬ P.IsStrip x ∧ C.kind x.1 ≠ .glued]
    at hends
  rw [h.card_sheets fun x => P.IsStrip x ∧ C.kind x.1 ≠ .glued] at hfix0
  unfold Pattern.eulerChar FlagSurface.eulerChar
  omega

omit hs in
/-- **The crossings left**: two fewer sheets at each marked gap in a lake. -/
theorem two_mul_crossings_kept :
    Nat.card {p : Point P.count // surgeryPair h p = p ∧ C.mark p.1 = true ∧
        C.kind p.1 = .lake} +
      2 * Nat.card {x : Place P.count // K x ∧ (C.mark x.1 = true ∧ C.kind x.1 = .lake)} =
      2 * P.crossings := by
  classical
  rw [P.two_mul_crossings, ← h.card_sheets fun x => C.mark x.1 = true ∧ C.kind x.1 = .lake]
  have hfst : ∀ p, (P.upperGap s p).1 = p.1 := fun p => by
    cases hp : s p
    · rw [upperGap_of_down hp]; rfl
    · rw [upperGap_of_up hp]; rfl
  have hall : ∑ d with C.mark d ∧ C.kind d = .lake, P.count d =
      Nat.card {p : Point P.count // C.mark p.1 = true ∧ C.kind p.1 = .lake} := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (P.count d))
      fun d => C.mark d = true ∧ C.kind d = .lake), Nat.card_sigma]
    rw [Finset.sum_subtype (F := inferInstance) (p := fun d => C.mark d = true ∧ C.kind d = .lake)
      _ (by simp)]
    simp
  rw [hall]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h1 h2 =>
    (surgeryPair_eq_self_iff h p).1 h1.1 h2.1)]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hfst,
    surgeryPair_eq_self_iff]
  by_cases hp : K (P.upperGap s p) <;> simp [hp]

end IsSurgeryGaps

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex

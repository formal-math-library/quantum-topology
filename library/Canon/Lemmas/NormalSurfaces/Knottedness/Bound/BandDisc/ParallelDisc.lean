/-
The parallel of a band disc is a disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.ParallelPoints
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.TwoInvolutions

/-!
# The parallel of a band disc is a disc

The parallel has the polygons of the piece cut out. Its points less its sides are those of the
piece: both have the same inner points and the same sides off the boundary, and on a surface with
boundary the remaining points and sides balance. So it is a disc. It crosses a marked edge where
the piece does inside, and twice at each kept lake end on the rim, so at most three times.

## Main results

* `IsCutBandDisc.isDisc_parallel`: the parallel is a disc.
* `IsCutBandDisc.crossings_parallel_le`: it has at most three crossings.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

variable {Φ : Type*}

/-- Twice the classes are twice those without a fixed point of the second involution, with its
fixed points. -/
theorem two_mul_numCircles_eq_add_fixed [Finite Φ] {a b : Perm Φ} (ha : ∀ φ, a (a φ) = φ)
    (haf : ∀ φ, a φ ≠ φ) (hb : ∀ φ, b (b φ) = φ) :
    2 * numCircles a b = 2 * Nat.card {q : Quotient (circleSetoid a b) //
      ¬ ∃ x, b x = x ∧ Quotient.mk _ x = q} + Nat.card {x // b x = x} := by
  classical
  rw [numCircles, ← two_mul_card_fixed_classes ha haf hb, ← mul_add, ← Nat.card_sum]
  exact congrArg _ (Nat.card_congr (((Equiv.sumComm _ _).trans
    (Equiv.sumCompl fun q => ∃ x, b x = x ∧ Quotient.mk _ x = q)).symm))

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)

include h in
/-- The pieces of curves are the classes of the whole surface. -/
theorem circleSetoid_pieceArc_pieceFlip :
    circleSetoid h.pieceArc h.pieceFlip = (circleSetoid P.arc P.flipPoint).comap Subtype.val :=
  FlagMove.circleSetoid_subtypePerm _ _

include h in
/-- A curve of the piece has a side that is kept. -/
theorem exists_side_of_mem (hI : ∃ p, A p ∧ I p) {a : Point P.count} (ha : A a) :
    ∃ p, (A p ∧ I p) ∧ circleSetoid P.arc P.flipPoint a p := by
  by_contra hn
  obtain ⟨p, hp⟩ := hI
  have hstep : ∀ u v, Relation.EqvGen (fun u v => A u ∧
      (v = P.arc u ∨ v = P.flipPoint u ∨ v = P.pieceGlue I u)) u v →
      (circleSetoid P.arc P.flipPoint a u ↔ circleSetoid P.arc P.flipPoint a v) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      obtain ⟨hu, rfl | rfl | rfl⟩ := e
      · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ u),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ u))⟩
      · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_right _ _ u),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right _ _ u))⟩
      · by_cases hu' : I u
        · simp only [pieceGlue, if_pos hu']
          exact iff_of_false (fun e => hn ⟨u, ⟨hu, hu'⟩, e⟩)
            fun e => hn ⟨_, ⟨(h.mem u hu').2, (h.side_glue u).2 hu'⟩, e⟩
        · simp [pieceGlue, hu']
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hn ⟨p, hp, (hstep _ _ (h.connected a p ha hp.1)).1 (Setoid.refl' _ a)⟩

include h in
/-- A class of the piece without a fixed point of the gluing holds all sides at its point. -/
theorem mem_class_of_forall_ne {p : {p // A p}}
    (hp : ∀ x, circleSetoid h.pieceFlip h.pieceCross p x → h.pieceCross x ≠ x)
    {q : Point P.count}
    (hq : circleSetoid P.flipPoint P.gluePoint p.1 q) :
    ∃ hA : A q, circleSetoid h.pieceFlip h.pieceCross p ⟨q, hA⟩ := by
  let S : Point P.count → Prop := fun q =>
    ∃ hA : A q, circleSetoid h.pieceFlip h.pieceCross p ⟨q, hA⟩
  have hflip : ∀ u, S u → S (P.flipPoint u) := fun u ⟨hA, e⟩ =>
    ⟨(h.flip u).2 hA,
      Setoid.trans' _ e (circleSetoid_left h.pieceFlip h.pieceCross ⟨u, hA⟩)⟩
  have hglue : ∀ u, S u → S (P.gluePoint u) := fun u ⟨hA, e⟩ => by
    have hIu : I u := by_contra fun hn => hp _ e ((h.pieceCross_eq_self_iff _).2 (Or.inl hn))
    refine ⟨(h.mem u hIu).2, Setoid.trans' _ e ?_⟩
    have : (⟨P.gluePoint u, (h.mem u hIu).2⟩ : {p // A p}) = h.pieceCross ⟨u, hA⟩ :=
      Subtype.ext (by rw [coe_pieceCross, pieceGlue, if_pos hIu])
    rw [this]
    exact circleSetoid_right h.pieceFlip h.pieceCross _
  exact Eq.mp (show S p.1 = S q from circleSetoid_le (r := Setoid.ker S)
    (fun u => propext ⟨hflip u, fun hu => P.flipPoint_flipPoint u ▸ hflip _ hu⟩)
    (fun u => propext ⟨hglue u, fun hu => P.gluePoint_gluePoint u ▸ hglue _ hu⟩) hq)
    ⟨p.2, Setoid.refl' _ _⟩

include h hs

/-- A point of the parallel determines its point of the disc. -/
theorem eq_of_parallelPoint {z : Point (runPattern (h.isRunMarking hs)).count} {p q : Point P.count}
    {hp : A p ∧ I p} {hq : A q ∧ I q}
    (h1 : z = h.parallelPoint hs hp ∨
      (z = (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) ∧
        P.IsCutRim A I p))
    (h2 : z = h.parallelPoint hs hq ∨
      (z = (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hq) ∧
        P.IsCutRim A I q)) : p = q := by
  rcases h1 with h1 | ⟨h1, hr⟩ <;> rcases h2 with h2 | ⟨h2, hr'⟩
  · exact h.parallelPoint_inj hs (h1.symm.trans h2)
  · exact absurd hr' (h.not_isCutRim_of_flip_eq hs (h2.symm.trans h1))
  · exact absurd hr (h.not_isCutRim_of_flip_eq hs (h1.symm.trans h2))
  · exact h.parallelPoint_inj hs
      ((runPattern (h.isRunMarking hs)).flipPoint.injective (h1.symm.trans h2))

/-- The flip of a rim point is in a lake of the cut complex. -/
theorem kind_flip_parallelPoint {p : Point P.count} (hr : P.IsCutRim A I p) (hp : A p ∧ I p) :
    (C.cut P).kind ((runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp)).1 =
      .lake := by
  obtain ⟨r, e, -⟩ := h.exists_flip_eq_beside hs hr hp
  rw [e, cut_kind]
  rfl

/-- Two sides kept on one curve have their points on one polygon of the parallel. -/
theorem circleSetoid_parallelPoint {p q : Point P.count} (hp : A p ∧ I p) (hq : A q ∧ I q)
    (hpq : circleSetoid P.arc P.flipPoint p q) :
    circleSetoid (runPattern (h.isRunMarking hs)).arc (runPattern (h.isRunMarking hs)).flipPoint
      (h.parallelPoint hs hp) (h.parallelPoint hs hq) := by
  set E := runPattern (h.isRunMarking hs) with hE
  have hside : ∀ {a : Point P.count}, A a ∧ I a → A (P.arc a) ∧ I (P.arc a) := fun ha =>
    ⟨(h.arc _).2 ha.1, (h.side_arc _).2 ha.2⟩
  have harc : ∀ {a : Point P.count} (ha : A a ∧ I a),
      circleSetoid E.arc E.flipPoint (h.parallelPoint hs ha) (h.parallelPoint hs (hside ha)) :=
    fun ha => by
      rw [← h.arc_parallelPoint hs ha (hside ha)]
      exact circleSetoid_left _ _ _
  have key : ∀ n a, ∀ (ha : A a ∧ I a) (hb : A (P.turnStep^[n] a) ∧ I (P.turnStep^[n] a)),
      s a = false →
      circleSetoid E.arc E.flipPoint (h.parallelPoint hs ha) (h.parallelPoint hs hb) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hb hd
      rcases n.eq_zero_or_pos with rfl | hn
      · exact Setoid.refl' _ _
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      refine Setoid.trans' _ (harc ha) (Setoid.trans' _ (circleSetoid_right E.arc E.flipPoint _) ?_)
      have hd' : s (P.turnStep a) = false := by rw [turnStep, hs.flip, hs.arc, hd]; rfl
      by_cases hr : P.IsCutRim A I (P.arc a)
      · obtain ⟨k, hk, hlt, hrk, he⟩ := h.arc_lake_parallelPoint hs hr (hside ha)
          (by rw [hs.arc, hd]; rfl)
        refine Setoid.trans' _ (circleSetoid_left E.arc E.flipPoint _) ?_
        rw [he]
        refine Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right E.arc E.flipPoint _)) ?_
        have hkm : k ≤ m := not_lt.1 fun hmk => hlt m hmk hb.2
        have hsk : ∀ j, s (P.turnStep^[j] (P.turnStep a)) = false := fun j => by
          induction j with
          | zero => exact hd'
          | succ j ih' =>
            rw [Function.iterate_succ_apply']
            simp only [turnStep] at ih' ⊢
            rw [hs.flip, hs.arc, ih']
            rfl
        have e : P.turnStep^[m + 1] a = P.turnStep^[m - k] (P.turnStep^[k] (P.turnStep a)) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm, Function.iterate_succ_apply]
        rw [h.parallelPoint_congr hs e hb (e ▸ hb)]
        exact ih (m - k) (by omega) _ hk _ (hsk k)
      · have hg : A (P.turnStep a) ∧ I (P.turnStep a) :=
          ⟨(h.flip _).2 (hside ha).1,
            h.side_of_not_isCutRim (hside ha).1 hr (circleSetoid_left _ _ _)⟩
        rw [h.flipPoint_parallelPoint hs hr (hside ha) hg]
        exact ih m (by omega) _ hg hb hd'
  obtain ⟨p', hp', hd, hpp'⟩ : ∃ p', ∃ hp' : A p' ∧ I p', s p' = false ∧
      circleSetoid P.arc P.flipPoint p' p ∧
      circleSetoid E.arc E.flipPoint (h.parallelPoint hs hp) (h.parallelPoint hs hp') := by
    cases hd : s p
    · exact ⟨p, hp, hd, Setoid.refl' _ _, Setoid.refl' _ _⟩
    · exact ⟨_, hside hp, by rw [hs.arc, hd]; rfl, Setoid.symm' _ (circleSetoid_left _ _ p),
        harc hp⟩
  obtain ⟨q', hq', hd', hqq'⟩ : ∃ q', ∃ hq' : A q' ∧ I q', s q' = false ∧
      circleSetoid P.arc P.flipPoint q q' ∧
      circleSetoid E.arc E.flipPoint (h.parallelPoint hs hq) (h.parallelPoint hs hq') := by
    cases hd : s q
    · exact ⟨q, hq, hd, Setoid.refl' _ _, Setoid.refl' _ _⟩
    · exact ⟨_, hside hq, by rw [hs.arc, hd]; rfl, circleSetoid_left _ _ q, harc hq⟩
  refine Setoid.trans' _ hpp'.2 (Setoid.trans' _ ?_ (Setoid.symm' _ hqq'.2))
  have hwalk : ∀ k a, s (P.turnStep^[k] a) = s a := fun k a => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', turnStep, hs.flip, hs.arc, ih, Bool.not_not]
  obtain ⟨k, e | e⟩ := exists_iterate_of_circleSetoid (a := P.arc) (b := P.flipPoint) P.arc_arc
    P.flipPoint_flipPoint (Setoid.trans' _ hpp'.1 (Setoid.trans' _ hpq hqq'.1))
  · replace e : q' = P.turnStep^[k] p' := e
    rw [h.parallelPoint_congr hs e hq' (e ▸ hq')]
    exact key k p' hp' _ hd
  · replace e : q' = P.turnStep^[k] (P.arc p') := e
    rw [e, hwalk, hs.arc, hd] at hd'
    exact Bool.noConfusion hd'

omit hs in
/-- The gluing of the piece moves glued kept sides only. -/
private theorem side_of_pieceCross_ne {p : {p // A p}} (hp : h.pieceCross p ≠ p) :
    (A p.1 ∧ I p.1) ∧ C.kind p.1.1 = .glued := by
  obtain ⟨hI, hl⟩ := not_or.1 fun e => hp ((h.pieceCross_eq_self_iff p).2 e)
  refine ⟨⟨p.2, not_not.1 hI⟩, ?_⟩
  by_contra hk
  exact hp (Subtype.ext (by rw [coe_pieceCross, pieceGlue, if_pos (not_not.1 hI),
    P.gluePoint_eq_self hk]))

/-- Where the gluing of the parallel moves the point of a side, the side is glued. -/
private theorem kind_eq_of_gluePoint_ne {p : Point P.count} (hp : A p ∧ I p)
    (hne : (runPattern (h.isRunMarking hs)).gluePoint (h.parallelPoint hs hp) ≠
      h.parallelPoint hs hp) : C.kind p.1 = .glued := by
  by_contra hk
  exact hne (gluePoint_eq_self _ (by
    rw [h.fst_parallelPoint hs hp, kind_parallelDart]; exact hk))

/-- Beyond the rim the gluing fixes the parallel. -/
private theorem gluePoint_flip_rim {p : Point P.count} (hp : A p ∧ I p) (hr : P.IsCutRim A I p) :
    (runPattern (h.isRunMarking hs)).gluePoint
        ((runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp)) =
      (runPattern (h.isRunMarking hs)).flipPoint (h.parallelPoint hs hp) :=
  gluePoint_eq_self _ (by rw [h.kind_flip_parallelPoint hs hr hp]; decide)

/-- The gluings of the piece and of the parallel move equally many points. -/
private theorem card_moved :
    Nat.card {p // h.pieceCross p ≠ p} =
      Nat.card {z // (runPattern (h.isRunMarking hs)).gluePoint z ≠ z} := by
  classical
  set E := runPattern (h.isRunMarking hs) with hE
  refine Nat.card_eq_of_bijective
    (fun p => ⟨h.parallelPoint hs (h.side_of_pieceCross_ne p.2).1, gluePoint_ne ?_⟩) ⟨?_, ?_⟩
  · rw [h.fst_parallelPoint hs, kind_parallelDart]
    exact (h.side_of_pieceCross_ne p.2).2
  · intro p q e
    simp only [Subtype.mk.injEq] at e
    exact Subtype.ext (Subtype.ext (h.parallelPoint_inj hs e))
  · rintro ⟨z, hz⟩
    obtain ⟨p, hp, rfl | ⟨rfl, hr⟩⟩ := h.exists_parallelPoint hs z
    · refine ⟨⟨⟨p, hp.1⟩, fun e => ?_⟩, rfl⟩
      rcases (h.pieceCross_eq_self_iff _).1 e with hn | hl
      · exact hn hp.2
      · simp [h.kind_eq_of_gluePoint_ne hs hp hz] at hl
    · exact absurd (h.gluePoint_flip_rim hs hp hr) hz

/-- A class of the parallel without a fixed point of the gluing comes from one of the piece. -/
private theorem exists_free_point {z : Point (runPattern (h.isRunMarking hs)).count}
    (hq : ¬ ∃ x, (runPattern (h.isRunMarking hs)).gluePoint x = x ∧
      (Quotient.mk _ x : Quotient (circleSetoid (runPattern (h.isRunMarking hs)).flipPoint
        (runPattern (h.isRunMarking hs)).gluePoint)) = Quotient.mk _ z) :
    ∃ p, ∃ hp : A p ∧ I p, z = h.parallelPoint hs hp ∧
      ∀ x, circleSetoid h.pieceFlip h.pieceCross ⟨p, hp.1⟩ x → h.pieceCross x ≠ x := by
  classical
  let E := runPattern (h.isRunMarking hs)
  have hB := h.isBorderedSurface_piece
  obtain ⟨p, hp, hz⟩ : ∃ p, ∃ hp : A p ∧ I p, z = h.parallelPoint hs hp := by
    obtain ⟨p, hp, rfl | ⟨rfl, hr⟩⟩ := h.exists_parallelPoint hs z
    · exact ⟨p, hp, rfl⟩
    · exact absurd ⟨_, h.gluePoint_flip_rim hs hp hr, rfl⟩ hq
  subst hz
  let Q : {p // A p} → Prop := fun u => ∃ hu : I u.1, circleSetoid E.flipPoint E.gluePoint
    (h.parallelPoint hs hp) (h.parallelPoint hs ⟨u.2, hu⟩)
  have hQ : ∀ u, Q u → ¬ P.IsCutRim A I u.1 ∧ C.kind u.1.1 = .glued := by
    rintro u ⟨hu, e⟩
    refine ⟨fun hr => hq ⟨_, h.gluePoint_flip_rim hs ⟨u.2, hu⟩ hr, Quotient.sound (Setoid.symm' _
      (Setoid.trans' _ e (circleSetoid_left E.flipPoint E.gluePoint _)))⟩, ?_⟩
    exact h.kind_eq_of_gluePoint_ne hs ⟨u.2, hu⟩ fun hfix =>
        hq ⟨_, hfix, Quotient.sound (Setoid.symm' _ e)⟩
  have hQf : ∀ u, Q u → Q (h.pieceFlip u) := by
    intro u hu
    have hr := (hQ u hu).1
    obtain ⟨hI, e⟩ := hu
    refine ⟨h.side_of_not_isCutRim u.2 hr (circleSetoid_left _ _ u.1), Setoid.trans' _ e ?_⟩
    exact (h.flipPoint_parallelPoint hs hr _ _) ▸ circleSetoid_left E.flipPoint E.gluePoint _
  have hQg : ∀ u, Q u → Q (h.pieceCross u) := by
    intro u hu
    obtain ⟨hI, e⟩ := hu
    have he : (h.pieceCross u).1 = P.gluePoint u.1 := by
      rw [coe_pieceCross, pieceGlue, if_pos hI]
    refine ⟨he ▸ (h.side_glue _).2 hI, Setoid.trans' _ e ?_⟩
    rw [h.parallelPoint_congr hs he _ ⟨(h.mem _ hI).2, (h.side_glue _).2 hI⟩,
      ← h.gluePoint_parallelPoint hs ⟨u.2, hI⟩]
    exact circleSetoid_right E.flipPoint E.gluePoint _
  refine ⟨p, hp, rfl, fun x e hx => ?_⟩
  have hQx : Q x := Eq.mp (show Q ⟨p, hp.1⟩ = Q x from circleSetoid_le (r := Setoid.ker Q)
    (fun u => propext ⟨hQf u, fun hu => hB.invol₁ u ▸ hQf _ hu⟩)
    (fun u => propext ⟨hQg u, fun hu => hB.invol₂ u ▸ hQg _ hu⟩) e)
    ⟨hp.2, Setoid.refl' _ _⟩
  rcases (h.pieceCross_eq_self_iff x).1 hx with hn | hl
  · exact hn hQx.1
  · simp [(hQ x hQx).2] at hl

/-- The classes without a fixed point of the gluing are as many in the piece and in the
parallel. -/
private theorem card_free_classes :
    Nat.card {q : Quotient (circleSetoid h.pieceFlip h.pieceCross) //
      ¬ ∃ x, h.pieceCross x = x ∧ Quotient.mk _ x = q} =
    Nat.card {q : Quotient (circleSetoid (runPattern (h.isRunMarking hs)).flipPoint
        (runPattern (h.isRunMarking hs)).gluePoint) //
      ¬ ∃ x, (runPattern (h.isRunMarking hs)).gluePoint x = x ∧ Quotient.mk _ x = q} := by
  classical
  set E := runPattern (h.isRunMarking hs) with hE
  have hmoved : ∀ {p : {p // A p}}, h.pieceCross p ≠ p → (A p.1 ∧ I p.1) ∧ C.kind p.1.1 = .glued :=
    fun hp => h.side_of_pieceCross_ne hp
  have hinner : ∀ {p : {p // A p}},
      (∀ x, circleSetoid h.pieceFlip h.pieceCross p x → h.pieceCross x ≠ x) →
      ¬ P.IsCutRim A I p.1 := by
    rintro p hp ⟨q, hq, hA, hn⟩
    obtain ⟨hA', e⟩ := h.mem_class_of_forall_ne hp hq
    exact hp _ e ((h.pieceCross_eq_self_iff _).2 (Or.inl hn))
  let G : {p // A p} → Prop := fun p =>
    ∀ x, circleSetoid h.pieceFlip h.pieceCross p x → h.pieceCross x ≠ x
  have hG : ∀ {p x}, G p → circleSetoid h.pieceFlip h.pieceCross p x → G x :=
    fun hp e y hy => hp y (Setoid.trans' _ e hy)
  have hXf : ∀ {p} (hp : G p),
      E.flipPoint (h.parallelPoint hs (hmoved (hp p (Setoid.refl' _ p))).1) =
      h.parallelPoint hs (hmoved (hG hp (circleSetoid_left h.pieceFlip h.pieceCross p) _
        (Setoid.refl' _ _))).1 := fun hp =>
    h.flipPoint_parallelPoint hs (hinner hp) _ _
  have hXg : ∀ {p} (hp : G p),
      E.gluePoint (h.parallelPoint hs (hmoved (hp p (Setoid.refl' _ p))).1) =
      h.parallelPoint hs (hmoved (hG hp (circleSetoid_right h.pieceFlip h.pieceCross p) _
        (Setoid.refl' _ _))).1 := fun {p} hp => by
    have hpI := (hmoved (hp p (Setoid.refl' _ p))).1.2
    rw [h.gluePoint_parallelPoint hs _ ⟨(h.mem _ hpI).2, (h.side_glue _).2 hpI⟩]
    exact h.parallelPoint_congr hs (by rw [coe_pieceCross, pieceGlue, if_pos hpI]) _ _
  have hfwd : ∀ {p x} (hp : G p) (e : circleSetoid h.pieceFlip h.pieceCross p x),
      circleSetoid E.flipPoint E.gluePoint (h.parallelPoint hs (hmoved (hp p (Setoid.refl' _ p))).1)
        (h.parallelPoint hs (hmoved (hp x e)).1) := by
    suffices key : ∀ p x, circleSetoid h.pieceFlip h.pieceCross p x → ∀ (hp : G p) (hx : G x),
        circleSetoid E.flipPoint E.gluePoint
          (h.parallelPoint hs (hmoved (hp p (Setoid.refl' _ p))).1)
          (h.parallelPoint hs (hmoved (hx x (Setoid.refl' _ x))).1) from
      fun {p x} hp e => key p x e hp (hG hp e)
    intro p x e
    induction e with
    | rel p x e =>
      intro hp hx
      rcases e with rfl | rfl
      · rw [← hXf hp]
        exact circleSetoid_left _ _ _
      · rw [← hXg hp]
        exact circleSetoid_right _ _ _
    | refl p => exact fun _ _ => Setoid.refl' _ _
    | symm p x _ ih => exact fun hp hx => Setoid.symm' _ (ih hx hp)
    | trans p x y e _ ih ih' =>
      exact fun hp hy => Setoid.trans' _ (ih hp (hG hp e)) (ih' (hG hp e) hy)
  have hback : ∀ {p} (hp : G p) {z}, circleSetoid E.flipPoint E.gluePoint
      (h.parallelPoint hs (hmoved (hp p (Setoid.refl' _ p))).1) z →
      ∃ x, ∃ e : circleSetoid h.pieceFlip h.pieceCross p x,
        z = h.parallelPoint hs (hmoved (hp x e)).1 := by
    intro p hp z hz
    let T : Point E.count → Prop := fun z =>
      ∃ x, ∃ e : circleSetoid h.pieceFlip h.pieceCross p x,
      z = h.parallelPoint hs (hmoved (hp x e)).1
    have hTf : ∀ z, T z → T (E.flipPoint z) := by
      rintro _ ⟨x, e, rfl⟩
      exact ⟨_, Setoid.trans' _ e (circleSetoid_left _ _ x), hXf (hG hp e)⟩
    have hTg : ∀ z, T z → T (E.gluePoint z) := by
      rintro _ ⟨x, e, rfl⟩
      exact ⟨_, Setoid.trans' _ e (circleSetoid_right _ _ x), hXg (hG hp e)⟩
    exact Eq.mp (show T _ = T z from circleSetoid_le (r := Setoid.ker T)
      (fun u => propext ⟨hTf u, fun hu => E.flipPoint_flipPoint u ▸ hTf _ hu⟩)
      (fun u => propext ⟨hTg u, fun hu => E.gluePoint_gluePoint u ▸ hTg _ hu⟩) hz)
      ⟨p, Setoid.refl' _ p, rfl⟩
  have hof : ∀ {q : Quotient (circleSetoid h.pieceFlip h.pieceCross)},
      (¬ ∃ x, h.pieceCross x = x ∧ Quotient.mk _ x = q) → G q.out := fun hq x e hx =>
    hq ⟨x, hx, (Quotient.sound (Setoid.symm' _ e)).trans (Quotient.out_eq _)⟩
  refine Nat.card_eq_of_bijective (fun q => ⟨Quotient.mk _
    (h.parallelPoint hs (hmoved (hof q.2 q.1.out (Setoid.refl' _ _))).1), ?_⟩) ⟨?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨x, hx, rfl⟩ := hback (hof q.2) (Setoid.symm' _ (Quotient.exact e))
    rw [hXg (hG (hof q.2) hx)] at hz
    exact hof q.2 x hx (Subtype.ext (h.parallelPoint_inj hs hz))
  · intro q q' e
    obtain ⟨x, hx, e'⟩ := hback (hof q.2) (Quotient.exact (congrArg Subtype.val e))
    have hxq : x = q'.1.out := Subtype.ext (h.parallelPoint_inj hs e').symm
    refine Subtype.ext ?_
    rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1, ← hxq]
    exact Quotient.sound hx
  · rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p, hp, rfl, hGp⟩ := exists_free_point h hs hq
    refine ⟨⟨Quotient.mk _ ⟨p, hp.1⟩, fun ⟨x, hx, e⟩ =>
      hGp x (Setoid.symm' _ (Quotient.exact e)) hx⟩, Subtype.ext ?_⟩
    exact Quotient.sound (Setoid.symm' _ (hfwd hGp (Setoid.symm' _ (Quotient.mk_out _))))

/-- The parallel has as many points less sides as the piece. -/
theorem numCircles_parallel_sub :
    (numCircles (runPattern (h.isRunMarking hs)).flipPoint
        (runPattern (h.isRunMarking hs)).gluePoint : ℤ) -
      numCircles (runPattern (h.isRunMarking hs)).arc (runPattern (h.isRunMarking hs)).gluePoint =
    (numCircles h.pieceFlip h.pieceCross : ℤ) - numCircles h.pieceArc h.pieceCross := by
  classical
  have hmove := h.card_moved hs
  have hclasses := h.card_free_classes hs
  set E := runPattern (h.isRunMarking hs) with hE
  have hB := h.isBorderedSurface_piece
  have hBE := E.isBorderedSurface
  have e1 := two_mul_numCircles_eq_add_fixed hBE.invol₁ hBE.ne₁ hBE.invol₂
  have e2 := two_mul_numCircles_eq_add_fixed hB.invol₁ hB.ne₁ hB.invol₂
  have e3 := hBE.four_mul_numCircles_sides
  have e4 := hB.four_mul_numCircles_sides
  have e5 := Nat.card_congr (Equiv.sumCompl fun z => E.gluePoint z = z)
  have e6 := Nat.card_congr (Equiv.sumCompl fun p => h.pieceCross p = p)
  rw [Nat.card_sum] at e5 e6
  rw [hclasses] at e2
  simp only [ne_eq] at hmove
  omega

/-- The polygons of the parallel are the curves of the piece. -/
theorem numCircles_parallel_polygons (hI : ∃ p, A p ∧ I p) :
    numCircles (runPattern (h.isRunMarking hs)).arc (runPattern (h.isRunMarking hs)).flipPoint =
      numCircles h.pieceArc h.pieceFlip := by
  set E := runPattern (h.isRunMarking hs) with hE
  choose f hf using h.exists_parallelPoint hs
  let T : Point E.count → Quotient (circleSetoid h.pieceArc h.pieceFlip) := fun z =>
    Quotient.mk _ ⟨f z, (hf z).1.1⟩
  have hT : ∀ {z p} (hp : A p ∧ I p), (z = h.parallelPoint hs hp ∨
      (z = E.flipPoint (h.parallelPoint hs hp) ∧ P.IsCutRim A I p)) →
      T z = Quotient.mk _ ⟨p, hp.1⟩ := fun {z p} hp hz => by
    obtain ⟨hfz, hz'⟩ := hf z
    exact congrArg _ (Subtype.ext (h.eq_of_parallelPoint hs hz' hz))
  have hsound : ∀ {a b : Point P.count} (ha : A a) (hb : A b),
      circleSetoid P.arc P.flipPoint a b →
      (Quotient.mk (circleSetoid h.pieceArc h.pieceFlip) ⟨a, ha⟩) = Quotient.mk _ ⟨b, hb⟩ :=
    fun ha hb e => Quotient.sound (h.circleSetoid_pieceArc_pieceFlip ▸ (e :
      (circleSetoid P.arc P.flipPoint).comap Subtype.val ⟨_, ha⟩ ⟨_, hb⟩))
  have hflip : ∀ z, T z = T (E.flipPoint z) := by
    intro z
    obtain ⟨p, hp, rfl | ⟨rfl, hr⟩⟩ := h.exists_parallelPoint hs z
    · by_cases hr : P.IsCutRim A I p
      · rw [hT hp (Or.inl rfl), hT hp (Or.inr ⟨rfl, hr⟩)]
      · have hq : A (P.flipPoint p) ∧ I (P.flipPoint p) :=
          ⟨(h.flip p).2 hp.1, h.side_of_not_isCutRim hp.1 hr (circleSetoid_left _ _ p)⟩
        rw [hT hp (Or.inl rfl), hT hq (Or.inl (h.flipPoint_parallelPoint hs hr hp hq))]
        exact hsound _ _ (circleSetoid_right _ _ p)
    · rw [hT hp (Or.inr ⟨rfl, hr⟩), hT hp (Or.inl (E.flipPoint_flipPoint _))]
  have harc : ∀ z, T z = T (E.arc z) := by
    intro z
    obtain ⟨p, hp, rfl | ⟨rfl, hr⟩⟩ := h.exists_parallelPoint hs z
    · have hq : A (P.arc p) ∧ I (P.arc p) := ⟨(h.arc p).2 hp.1, (h.side_arc p).2 hp.2⟩
      rw [hT hp (Or.inl rfl), hT hq (Or.inl (h.arc_parallelPoint hs hp hq))]
      exact hsound _ _ (circleSetoid_left _ _ p)
    have up : ∀ {p} (hp : A p ∧ I p) (hr : P.IsCutRim A I p), s p = true →
        T (E.flipPoint (h.parallelPoint hs hp)) =
          T (E.arc (E.flipPoint (h.parallelPoint hs hp))) := by
      intro p hp hr hu
      obtain ⟨k, hk, -, hrk, he⟩ := h.arc_lake_parallelPoint hs hr hp hu
      rw [hT hp (Or.inr ⟨rfl, hr⟩), hT hk (Or.inr ⟨he, hrk⟩)]
      refine hsound _ _ (Setoid.trans' _ (circleSetoid_right _ _ p) ?_)
      clear hk hrk he
      induction k with
      | zero => exact Setoid.refl' _ _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Setoid.trans' _ ih
          (Setoid.trans' _ (circleSetoid_left _ _ _) (circleSetoid_right _ _ _))
    cases hu : s p
    swap
    · exact up hp hr hu
    obtain ⟨q, hq, he | ⟨he, hrq⟩⟩ := h.exists_parallelPoint hs
      (E.arc (E.flipPoint (h.parallelPoint hs hp)))
    · have hq' : A (P.arc q) ∧ I (P.arc q) := ⟨(h.arc q).2 hq.1, (h.side_arc q).2 hq.2⟩
      have e := congrArg E.arc he
      rw [E.arc_arc, h.arc_parallelPoint hs hq hq'] at e
      exact absurd hr (h.not_isCutRim_of_flip_eq hs e)
    · cases huq : s q
      · exfalso
        rw [h.parallelPoint_of_down hs hp hu, h.parallelPoint_of_down hs hq huq,
          h.flipPoint_headPoint hs _ (((h.isRunMarking hs).tail_flip _).2
            (h.head_parallelDart hs hp hu)),
          h.flipPoint_headPoint hs _ (((h.isRunMarking hs).tail_flip _).2
            (h.head_parallelDart hs hq huq))] at he
        exact tailPoint_ne_headPoint _ _
          (he.symm.trans ((h.isRunMarking hs).markArc_tailPoint _))
      · have e := up hq hrq huq
        rw [← he, E.arc_arc] at e
        exact e.symm
  refine Nat.card_eq_of_bijective (Quotient.lift T fun z w e => circleSetoid_le
    (r := Setoid.ker T) harc hflip e) ⟨?_, ?_⟩
  · rintro ⟨z⟩ ⟨w⟩ e
    have e' : circleSetoid P.arc P.flipPoint (f z) (f w) := by
      have e' := Quotient.exact (show T z = T w from e)
      rwa [h.circleSetoid_pieceArc_pieceFlip] at e'
    have hz : ∀ z, circleSetoid E.arc E.flipPoint z (h.parallelPoint hs (hf z).1) := fun z => by
      rcases (hf z).2 with hz | ⟨hz, -⟩
      · exact (congrArg _ hz).mp (Setoid.refl' _ z)
      · exact Setoid.trans' _ (circleSetoid_right E.arc E.flipPoint z)
          ((congrArg (fun u => E.flipPoint u) hz).trans (E.flipPoint_flipPoint _) ▸
            Setoid.refl' _ (E.flipPoint z))
    exact Quotient.sound (Setoid.trans' _ (hz z) (Setoid.trans' _
      (h.circleSetoid_parallelPoint hs (hf z).1 (hf w).1 e') (Setoid.symm' _ (hz w))))
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, e⟩ := h.exists_side_of_mem hI ha
    exact ⟨Quotient.mk _ (h.parallelPoint hs hp),
      (hT hp (Or.inl rfl)).trans (hsound _ _ (Setoid.symm' _ e))⟩

/-- The parallel is connected. -/
theorem isConnected_parallel (hI : ∃ p, A p ∧ I p) :
    (runPattern (h.isRunMarking hs)).IsConnected := by
  set E := runPattern (h.isRunMarking hs) with hE
  let S : Setoid (Point E.count) :=
    Relation.EqvGen.setoid fun x y => y = E.arc x ∨ y = E.flipPoint x ∨ y = E.gluePoint x
  have hpoly : circleSetoid E.arc E.flipPoint ≤ S :=
    circleSetoid_le (fun x => Relation.EqvGen.rel _ _ (Or.inl rfl))
      fun x => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  choose f hf hfr using fun a : {p // A p} => h.exists_side_of_mem hI a.2
  let c : {p // A p} → Quotient S := fun a => Quotient.mk S (h.parallelPoint hs (hf a))
  have hc : ∀ (a : {p // A p}) {p} (hp : A p ∧ I p), circleSetoid P.arc P.flipPoint a.1 p →
      c a = Quotient.mk S (h.parallelPoint hs hp) := fun a p hp e =>
    Quotient.sound (hpoly (h.circleSetoid_parallelPoint hs (hf a) hp
      (Setoid.trans' _ (Setoid.symm' _ (hfr a)) e)))
  have hstep : ∀ a b : {p // A p}, circleSetoid P.arc P.flipPoint a.1 b.1 → c a = c b :=
    fun a b e => hc a (hf b) (Setoid.trans' _ e (hfr b))
  have hall : ∀ a b, c a = c b := fun a b => FlagSurface.flagSetoid_le (r := Setoid.ker c)
    (fun x => hstep x (h.pieceArc x) (circleSetoid_left _ _ x.1))
    (fun x => hstep x (h.pieceFlip x) (circleSetoid_right _ _ x.1))
    (fun x => by
      by_cases hx : I x.1
      · have hg : A (P.gluePoint x.1) ∧ I (P.gluePoint x.1) :=
          ⟨(h.mem _ hx).2, (h.side_glue _).2 hx⟩
        have e : h.pieceCross x = ⟨P.gluePoint x.1, hg.1⟩ :=
          Subtype.ext (by rw [coe_pieceCross, pieceGlue, if_pos hx])
        show c x = c (h.pieceCross x)
        rw [e, hc x ⟨x.2, hx⟩ (Setoid.refl' _ _), hc ⟨_, hg.1⟩ hg (Setoid.refl' _ _),
          ← h.gluePoint_parallelPoint hs ⟨x.2, hx⟩ hg]
        exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
      · show c x = c (h.pieceCross x)
        rw [(h.pieceCross_eq_self_iff x).2 (Or.inl hx)]) (h.isConnected_piece a b)
  have hz : ∀ z, ∃ p, ∃ hp : A p ∧ I p,
      Quotient.mk S z = Quotient.mk S (h.parallelPoint hs hp) := by
    intro z
    obtain ⟨p, hp, rfl | ⟨rfl, -⟩⟩ := h.exists_parallelPoint hs z
    · exact ⟨p, hp, rfl⟩
    · exact ⟨p, hp, Quotient.sound (hpoly (Setoid.symm' _ (circleSetoid_right _ _ _)))⟩
  intro x y
  obtain ⟨p, hp, ex⟩ := hz x
  obtain ⟨q, hq, ey⟩ := hz y
  refine Quotient.exact (s := S) ?_
  rw [ex, ey, ← hc ⟨p, hp.1⟩ hp (Setoid.refl' _ _),
    ← hc ⟨q, hq.1⟩ hq (Setoid.refl' _ _)]
  exact hall _ _

omit hs in
/-- Some side kept ends at the rim. -/
theorem exists_side_isCutRim (hI : ∃ p, A p ∧ I p) :
    ∃ p, (A p ∧ I p) ∧ P.IsCutRim A I p := by
  by_contra hn
  obtain ⟨a, ha⟩ := h.exists_frontier
  obtain ⟨p, hp, e⟩ := h.exists_side_of_mem hI ha.1
  let F : Point P.count → Prop := fun u => A u ∧ ¬ I u
  have hflip : ∀ u, F u → F (P.flipPoint u) := fun u hu =>
    ⟨(h.flip u).2 hu.1, fun hI' => hn ⟨_, ⟨(h.flip u).2 hu.1, hI'⟩,
      ⟨u, Setoid.symm' _ (circleSetoid_left _ _ u), hu⟩⟩⟩
  exact (Eq.mp (show F a = F p from circleSetoid_le (r := Setoid.ker F)
    (fun u => propext ⟨h.frontier_arc, fun hu => P.arc_arc u ▸ h.frontier_arc hu⟩)
    (fun u => propext ⟨hflip u, fun hu => P.flipPoint_flipPoint u ▸ hflip _ hu⟩) e) ha).2 hp.2

/-- **The parallel of a band disc is a disc.** -/
theorem isDisc_parallel (hI : ∃ p, A p ∧ I p) : (runPattern (h.isRunMarking hs)).IsDisc := by
  refine ⟨h.isConnected_parallel hs hI, ?_, ?_⟩
  · have := h.eulerChar_piece
    have := h.numCircles_parallel_sub hs
    have := h.numCircles_parallel_polygons hs hI
    simp only [Pattern.eulerChar, FlagSurface.eulerChar] at *
    omega
  · obtain ⟨p, hp, hr⟩ := h.exists_side_isCutRim hI
    exact ⟨_, h.kind_flip_parallelPoint hs hr hp⟩

/-- **The parallel of a band disc has at most three crossings.** -/
theorem crossings_parallel_le : (runPattern (h.isRunMarking hs)).crossings ≤ 3 := by
  classical
  set E := runPattern (h.isRunMarking hs) with hE
  let M := {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ ¬ P.IsCutRim A I p}
  let L := {p // A p ∧ C.kind p.1 = .lake ∧ I p ∧ P.IsCutRim A I p}
  let Z := {z : Point E.count // (C.cut P).mark z.1 = true ∧ (C.cut P).kind z.1 = .lake}
  have hX : ∀ {p} (hp : A p ∧ I p), (C.cut P).mark (h.parallelPoint hs hp).1 = true ↔
      if P.IsCutRim A I p then C.kind p.1 = .lake else C.mark p.1 = true := by
    intro p hp
    rw [h.fst_parallelPoint hs hp]
    split_ifs with hr
    · obtain ⟨r, e, hk⟩ := h.exists_parallelDart_eq_along hs hr
      rw [e, cut_mark]
      simp [cutMark, hk]
    · rw [parallelDart_of_not_rim hr, cut_mark]
      simp [cutMark, fst_upperGap]
  have hk : ∀ {p} (hp : A p ∧ I p), (C.cut P).kind (h.parallelPoint hs hp).1 = C.kind p.1 :=
    fun hp => by rw [h.fst_parallelPoint hs hp, kind_parallelDart]
  have hY : ∀ {p} (hp : A p ∧ I p), P.IsCutRim A I p →
      ((C.cut P).mark (E.flipPoint (h.parallelPoint hs hp)).1 = true ↔ C.kind p.1 = .lake) := by
    intro p hp hr
    obtain ⟨r, e, hr'⟩ := h.exists_flip_eq_beside hs hr hp
    rw [e, cut_mark]
    simp [cutMark, hr']
  let toZ : M ⊕ (L ⊕ L) → Z := Sum.elim
    (fun p => ⟨h.parallelPoint hs
      ⟨p.2.1, h.side_of_not_isCutRim p.2.1 p.2.2.2.2 (Setoid.refl' _ _)⟩,
      (hX _).2 (by rw [if_neg p.2.2.2.2]; exact p.2.2.2.1), (hk _).trans p.2.2.1⟩)
    (Sum.elim
      (fun p => ⟨h.parallelPoint hs ⟨p.2.1, p.2.2.2.1⟩,
        (hX _).2 (by rw [if_pos p.2.2.2.2]; exact p.2.2.1), (hk _).trans p.2.2.1⟩)
      fun p => ⟨E.flipPoint (h.parallelPoint hs ⟨p.2.1, p.2.2.2.1⟩),
        (hY _ p.2.2.2.2).2 p.2.2.1, h.kind_flip_parallelPoint hs p.2.2.2.2 _⟩)
  have hcard : Nat.card M + (Nat.card L + Nat.card L) = Nat.card Z := by
    rw [← Nat.card_sum, ← Nat.card_sum]
    refine Nat.card_eq_of_bijective toZ ⟨?_, ?_⟩
    · rintro (p | p | p) (q | q | q) e <;> replace e := congrArg Subtype.val e
      all_goals simp only [toZ, Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (Subtype.ext (h.parallelPoint_inj hs e))
      · exact absurd (h.parallelPoint_inj hs e ▸ q.2.2.2.2) p.2.2.2.2
      · exact absurd q.2.2.2.2 (h.not_isCutRim_of_flip_eq hs e.symm)
      · exact absurd (h.parallelPoint_inj hs e ▸ p.2.2.2.2) q.2.2.2.2
      · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (h.parallelPoint_inj hs e))
      · exact absurd q.2.2.2.2 (h.not_isCutRim_of_flip_eq hs e.symm)
      · exact absurd p.2.2.2.2 (h.not_isCutRim_of_flip_eq hs e)
      · exact absurd p.2.2.2.2 (h.not_isCutRim_of_flip_eq hs e)
      · exact congrArg (fun x => Sum.inr (Sum.inr x))
          (Subtype.ext (h.parallelPoint_inj hs (E.flipPoint.injective e)))
    · rintro ⟨z, hm, hl⟩
      obtain ⟨p, hp, rfl | ⟨rfl, hr⟩⟩ := h.exists_parallelPoint hs z
      · rw [hk] at hl
        rw [hX] at hm
        by_cases hr : P.IsCutRim A I p
        · exact ⟨.inr (.inl ⟨p, hp.1, hl, hp.2, hr⟩), rfl⟩
        · rw [if_neg hr] at hm
          exact ⟨.inl ⟨p, hp.1, hl, hm, hr⟩, rfl⟩
      · exact ⟨.inr (.inr ⟨p, hp.1, (hY hp hr).1 hm, hp.2, hr⟩), rfl⟩
  have hsum : ∑ d with (C.cut P).mark d ∧ (C.cut P).kind d = .lake, E.count d = Nat.card Z := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_eq_of_equiv (Equiv.refl _)]
    rw [Finset.sum_congr rfl fun d _ => (Fintype.card_fin (E.count d)).symm,
      show (Finset.univ.filter fun z : Point E.count =>
        (C.cut P).mark z.1 = true ∧ (C.cut P).kind z.1 = .lake) =
        (Finset.univ.filter fun d => (C.cut P).mark d = true ∧ (C.cut P).kind d = .lake).sigma
          fun _ => Finset.univ from Finset.ext fun z => by simp, Finset.card_sigma]
    rfl
  have hle : Nat.card L + Nat.card M / 2 ≤ 3 := h.crossings_le
  show (∑ d with (C.cut P).mark d ∧ (C.cut P).kind d = .lake, E.count d) / 2 ≤ 3
  omega

end IsCutBandDisc

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness

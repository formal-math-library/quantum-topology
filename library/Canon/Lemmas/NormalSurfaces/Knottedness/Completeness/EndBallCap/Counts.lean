/-
The numbers of the pushed end ball and of the ball.
-/
import Canon.Lemmas.LinkPoly.Contraction
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Sides
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Piece

/-!
# The pushed end ball counted

The points of the surface inside the ball with sides in glued regions alone correspond to those of
the pushed end ball, the glued sides inside the ball to its glued sides, and the curves to its
curves. So, unless all sides of the ball are at exits, it is connected and its Euler characteristic
is the open one of the ball: one.

## Main results

* `IsEndBall.card_interior_capRun`, `card_gluedSides_capRun`, `card_curves_capRun`.
* `IsEndBall.eulerChar_capRun`, `IsEndBall.isConnected_capRun`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A surface is the piece of all its curves. -/
theorem openEuler_eq_eulerChar_self (T : C.Pattern) :
    T.openEuler (fun _ => True) = T.eulerChar := by
  classical
  let f' : ∀ f : Perm (Point T.count), Perm {p : Point T.count // True} := fun f =>
    f.subtypePerm (p := fun _ => True) fun _ => Iff.rfl
  have hn : ∀ f g : Perm (Point T.count), numCircles (f' f) (f' g) = numCircles f g :=
    fun f g => (Contraction.numCircles_congr _ _ _ _
      (Equiv.subtypeUnivEquiv fun _ => trivial) (fun _ => rfl) fun _ => rfl).symm
  rw [openEuler_eq_eulerChar (A := fun _ => True) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (f' T.arc) (f' T.flipPoint) (f' T.gluePoint) (fun _ => rfl) (fun _ => rfl)
    fun _ => (if_pos trivial).symm, eulerChar, hn, hn, hn]

/-- Sets of classes carried onto one another with their two involutions have equally many. -/
theorem card_classes_congr {Φ Ψ : Type*} [Finite Ψ] {a b : Perm Φ} {a' b' : Perm Ψ}
    {I : Set Φ} {J : Set Ψ} (ha : ∀ x, a x ∈ I ↔ x ∈ I) (hb : ∀ x, b x ∈ I ↔ x ∈ I)
    (ha' : ∀ x, a' x ∈ J ↔ x ∈ J) (hb' : ∀ x, b' x ∈ J ↔ x ∈ J) (f : I → J)
    (hf : Function.Bijective f) (hfa : ∀ x : I, (f ⟨a x, (ha _).2 x.2⟩).1 = a' (f x).1)
    (hfb : ∀ x : I, (f ⟨b x, (hb _).2 x.2⟩).1 = b' (f x).1) :
    Nat.card (Quotient ((circleSetoid a b).comap (Subtype.val : I → Φ))) =
      Nat.card (Quotient ((circleSetoid a' b').comap (Subtype.val : J → Ψ))) := by
  rw [← FlagMove.circleSetoid_subtypePerm ha hb, ← FlagMove.circleSetoid_subtypePerm ha' hb']
  exact (Contraction.numCircles_congr _ _ _ _ (Equiv.ofBijective f hf)
    (fun x => Subtype.ext (hfa x)) fun x => Subtype.ext (hfb x)).symm

/-- A set that an involution maps to itself, half of it into the other half, is twice a half. -/
theorem card_eq_two_mul_half {Φ : Type*} [Finite Φ] (g : Perm Φ) (hg : ∀ x, g (g x) = x)
    {S H : Φ → Prop} (hS : ∀ x, S x → S (g x)) (hH : ∀ x, S x → (H (g x) ↔ ¬ H x)) :
    Nat.card {x // S x} = 2 * Nat.card {x // S x ∧ H x} := by
  classical
  have e : Nat.card {x // S x ∧ ¬ H x} = Nat.card {x // S x ∧ H x} :=
    Nat.card_congr
      { toFun := fun x => ⟨g x.1, hS _ x.2.1, (hH _ x.2.1).2 x.2.2⟩
        invFun := fun x => ⟨g x.1, hS _ x.2.1, fun hh => (hH _ x.2.1).1 hh x.2.2⟩
        left_inv := fun x => Subtype.ext (hg _)
        right_inv := fun x => Subtype.ext (hg _) }
  rw [← Nat.card_congr (Equiv.sumCompl fun x : {x // S x} => H x.1), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S H),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S fun x => ¬ H x), e, two_mul]

variable {P : C.Pattern} {s : Point P.count → Bool} {b : Bool} {K : Finset (Fin C.size)}
  {U : Point P.count → Prop}

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hS hcap hs

/-- **The inner points correspond.** -/
theorem card_interior_capRun :
    Nat.card (Quotient ((circleSetoid (h.capRun hS hcap hs).flipPoint
        (h.capRun hS hcap hs).gluePoint).comap
      (Subtype.val : {z // True ∧ (h.capRun hS hcap hs).IsInner (fun _ => True) z ∧
        ∀ w, circleSetoid (h.capRun hS hcap hs).flipPoint (h.capRun hS hcap hs).gluePoint z w →
          ((C.cut P).unglue h.isUngluable_frontierRegions).kind w.1 = .glued} → _))) =
    Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
      (Subtype.val : {p // U p ∧ P.IsInner U p ∧
        ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued} → _))) := by
  set T := h.capRun hS hcap hs
  let I : Set (Point P.count) := {p | U p ∧ P.IsInner U p ∧
    ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued}
  let J : Set (Point T.count) := {z | True ∧ T.IsInner (fun _ => True) z ∧
    ∀ w, circleSetoid T.flipPoint T.gluePoint z w →
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind w.1 = .glued}
  have hI : ∀ x y, circleSetoid P.flipPoint P.gluePoint x y → (x ∈ I ↔ y ∈ I) := by
    suffices key : ∀ x y, circleSetoid P.flipPoint P.gluePoint x y → x ∈ I → y ∈ I from
      fun x y hxy => ⟨key x y hxy, key y x (Setoid.symm' _ hxy)⟩
    rintro x y hxy ⟨-, hin, hall⟩
    exact ⟨hin y hxy, fun q hq => hin q (Setoid.trans' _ hxy hq),
      fun q hq => hall q (Setoid.trans' _ hxy hq)⟩
  have hJ : ∀ x y, circleSetoid T.flipPoint T.gluePoint x y → (x ∈ J ↔ y ∈ J) := by
    suffices key : ∀ x y, circleSetoid T.flipPoint T.gluePoint x y → x ∈ J → y ∈ J from
      fun x y hxy => ⟨key x y hxy, key y x (Setoid.symm' _ hxy)⟩
    rintro x y hxy ⟨-, -, hall⟩
    exact ⟨trivial, fun _ _ => trivial, fun q hq => hall q (Setoid.trans' _ hxy hq)⟩
  have hplain : ∀ p : I, P.IsPlainPoint s b K U p.1 := fun p =>
    h.isPlainPoint_of_isInner hs p.2.1 p.2.2.1
  -- the point beside a plain point follows its class
  have hclass : ∀ {p q : Point P.count} (hp : P.IsPlainPoint s b K U p)
      (hq : P.IsPlainPoint s b K U q), circleSetoid P.flipPoint P.gluePoint p q →
      circleSetoid T.flipPoint T.gluePoint (h.sidePoint hs hS hcap hp)
        (h.sidePoint hs hS hcap hq) := by
    intro p q hp hq hpq
    induction hpq with
    | rel x y e =>
      rcases e with rfl | rfl
      · rw [← h.flipPoint_sidePoint hS hcap hs hp hq]
        exact circleSetoid_left _ _ _
      · rw [← h.gluePoint_sidePoint hS hcap hs hp hq]
        exact circleSetoid_right _ _ _
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ (ih hq hp)
    | trans x y z hxy _ ih ih' =>
      have hy := h.isPlainPoint_of_circle hs hp hxy
      exact Setoid.trans' _ (ih hp hy) (ih' hy hq)
  have hback : ∀ {p : Point P.count} (hp : P.IsPlainPoint s b K U p) {w : Point T.count},
      circleSetoid T.flipPoint T.gluePoint (h.sidePoint hs hS hcap hp) w →
      ∃ q, ∃ hq : P.IsPlainPoint s b K U q, circleSetoid P.flipPoint P.gluePoint p q ∧
        h.sidePoint hs hS hcap hq = w := by
    intro p hp w hw
    let F : Point T.count → Prop := fun w => ∃ q, ∃ hq : P.IsPlainPoint s b K U q,
      circleSetoid P.flipPoint P.gluePoint p q ∧ h.sidePoint hs hS hcap hq = w
    have hl : ∀ u, F u → F (T.flipPoint u) := by
      rintro u ⟨q, hq, hc, rfl⟩
      exact ⟨_, (h.isPlainPoint_flipPoint hs q).2 hq,
        Setoid.trans' _ hc (circleSetoid_left _ _ _), (h.flipPoint_sidePoint hS hcap hs hq _).symm⟩
    have hr : ∀ u, F u → F (T.gluePoint u) := by
      rintro u ⟨q, hq, hc, rfl⟩
      exact ⟨_, h.isPlainPoint_gluePoint hs hq,
        Setoid.trans' _ hc (circleSetoid_right _ _ _),
        (h.gluePoint_sidePoint hS hcap hs hq _).symm⟩
    exact (Iff.of_eq (circleSetoid_le (r := Setoid.ker F)
      (fun u => propext ⟨hl u, fun hu => T.flipPoint_flipPoint u ▸ hl _ hu⟩)
      (fun u => propext ⟨hr u, fun hu => T.gluePoint_gluePoint u ▸ hr _ hu⟩) hw)).1
      ⟨p, hp, Setoid.refl' _ _, rfl⟩
  have hmem : ∀ p : I, h.sidePoint hs hS hcap (hplain p) ∈ J := fun p =>
    ⟨trivial, fun _ _ => trivial, fun w hw => by
      obtain ⟨q, hq, hc, rfl⟩ := hback (hplain p) hw
      rw [h.kind_sidePoint hS hcap hs hq]
      exact p.2.2.2 q hc⟩
  refine (card_classes_congr
    (fun x => (hI _ _ (circleSetoid_left _ _ x)).symm)
    (fun x => (hI _ _ (circleSetoid_right _ _ x)).symm)
    (fun x => (hJ _ _ (circleSetoid_left _ _ x)).symm)
    (fun x => (hJ _ _ (circleSetoid_right _ _ x)).symm)
    (fun p : I => (⟨h.sidePoint hs hS hcap (hplain p), hmem p⟩ : J)) ⟨fun p q e => Subtype.ext
      (h.sidePoint_injective hS hcap hs (hplain p) (hplain q) (congrArg Subtype.val e)),
      fun z => ?_⟩
    (fun p => (h.flipPoint_sidePoint hS hcap hs (hplain p)
      ((h.isPlainPoint_flipPoint hs p.1).2 (hplain p))).symm)
    fun p => (h.gluePoint_sidePoint hS hcap hs (hplain p)
      (h.isPlainPoint_gluePoint hs (hplain p))).symm).symm
  obtain ⟨p, hp, e⟩ := h.exists_sidePoint_eq hS hcap hs z.2.2.2
  refine ⟨⟨p, hp.1, fun q hq => (h.isPlainPoint_of_circle hs hp hq).1, fun q hq => ?_⟩,
    Subtype.ext e⟩
  have hq' := h.isPlainPoint_of_circle hs hp hq
  rw [← h.kind_sidePoint hS hcap hs hq']
  exact z.2.2.2 _ (e ▸ hclass hp hq' hq)

/-- **The glued sides correspond.** -/
theorem card_gluedSides_capRun :
    Nat.card {z : Point (h.capRun hS hcap hs).count // True ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind z.1 = .glued ∧ True} =
    Nat.card {p // U p ∧ C.kind p.1 = .glued ∧ U (P.gluePoint p)} := by
  classical
  set T := h.capRun hS hcap hs
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  rw [card_eq_two_mul_half T.gluePoint T.gluePoint_gluePoint
      (H := fun z => ∃ u, ∃ hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U) u,
        z = tailPoint (head := bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U)) hu)
      (fun z hz => ⟨trivial, by
        rw [fst_gluePoint, PatternedComplex.kind_glue]
        exact hz.2.1, trivial⟩)
      fun z hz => ?_,
    card_eq_two_mul_half P.gluePoint P.gluePoint_gluePoint (H := fun p => s p = b)
      (fun p hp => ⟨hp.2.2, by rw [fst_gluePoint, C.kind_glue]; exact hp.2.1,
        by rw [P.gluePoint_gluePoint]; exact hp.1⟩)
      fun p hp => by rw [hs.glue _ hp.2.1]; cases s p <;> cases b <;> simp]
  swap
  · rcases eq_tailPoint_or_headPoint z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · refine iff_of_false ?_ fun hn => hn ⟨u, hu, rfl⟩
      rintro ⟨v, hv, e⟩
      refine tailPoint_ne_headPoint hv ((H.head_glue hz.2.1).2 hu) (e.symm.trans ?_)
      exact reversePoint_tailPoint _ _ _ ((PatternedComplex.glue_ne_iff _ _).2 hz.2.1) hu _
    · refine iff_of_true ⟨_, (H.tail_glue hz.2.1).2 hu, ?_⟩ ?_
      · exact reversePoint_headPoint _ _ _ ((PatternedComplex.glue_ne_iff _ _).2 hz.2.1) hu _
      · rintro ⟨v, hv, e⟩
        exact tailPoint_ne_headPoint hv hu e.symm
  congr 1
  have hex : ∀ p : {p // (U p ∧ C.kind p.1 = .glued ∧ U (P.gluePoint p)) ∧ s p = b},
      ∃ u, P.IsSideMark s b K U p.1 u := fun p => by
    by_cases hb : P.capBand s b K U ((C.cut P).next (cutEquiv P (.along p.1)))
    · exact ⟨_, Or.inr ⟨hb, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨hb, rfl⟩⟩
  choose m hm using hex
  have hmt : ∀ p, bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) (m p) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind (m p) = .glued :=
    fun p => h.bandEndTail_of_isSideMark hS hcap hs ⟨p.2.1.1, p.2.2⟩ p.2.1.2.1 p.2.1.2.2 (hm p)
  refine (Nat.card_eq_of_bijective
    (fun p => (⟨tailPoint (hmt p).1, ⟨trivial, (hmt p).2, trivial⟩, _, (hmt p).1, rfl⟩ :
      {z : Point T.count //
        (True ∧ ((C.cut P).unglue h.isUngluable_frontierRegions).kind z.1 = .glued ∧ True) ∧
        ∃ u, ∃ hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U) u, z = tailPoint hu}))
    ⟨fun p q e => Subtype.ext (isSideMark_inj (hm p) ?_), fun z => ?_⟩).symm
  · rw [show m p = m q from congrArg (fun z => z.1.1) e]
    exact hm q
  · obtain ⟨z, ⟨-, hz, -⟩, u, hu, rfl⟩ := z
    obtain ⟨p, hp, hk, hg, hpu⟩ := h.exists_isSideMark hS hcap hs hu hz
    let x : {p // (U p ∧ C.kind p.1 = .glued ∧ U (P.gluePoint p)) ∧ s p = b} :=
      ⟨p, ⟨hp.1, hk, hg⟩, hp.2⟩
    exact ⟨x, Subtype.ext (tailPoint_congr (head := bandEndHead
      (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U))
      (isSideMark_unique (hm x) hpu) (hmt x).1 hu)⟩

variable (hnd : ∃ p, U p ∧ U (P.gluePoint p))
include hnd

/-- **The curves correspond.** -/
theorem card_curves_capRun :
    Nat.card (Quotient ((circleSetoid (h.capRun hS hcap hs).arc
        (h.capRun hS hcap hs).flipPoint).comap (Subtype.val : {_z // True} → _))) =
      Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
        (Subtype.val : {p // U p} → _))) := by
  choose x hx using fun p : {p // U p} => h.exists_markOwner_eq hS hcap hs hnd p.2
  refine (Nat.card_eq_of_bijective (Quotient.lift (fun p => (Quotient.mk _ ⟨x p, trivial⟩ :
      Quotient ((circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint).comap
        (Subtype.val : {_z // True} → _)))) fun p q hpq => Quotient.sound ?_) ⟨?_, ?_⟩).symm
  · exact h.sameCurve_of_markOwner_eq hS hcap hs hnd
      (by rw [hx, hx]; exact congrArg some (Quotient.sound hpq))
  · rintro ⟨p⟩ ⟨q⟩ e
    change (Quotient.mk _ ⟨x p, trivial⟩ :
      Quotient ((circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint).comap
        (Subtype.val : {_z // True} → _))) = Quotient.mk _ ⟨x q, trivial⟩ at e
    have e₂ := Quotient.exact e
    have e' := h.markOwner_eq_of_sameCurve hS hcap hs e₂
    rw [hx, hx] at e'
    exact Quotient.sound (Quotient.exact (Option.some.inj e') :
      circleSetoid P.arc P.flipPoint p.1 q.1)
  · rintro ⟨z, -⟩
    obtain ⟨p, hp, e⟩ := h.markOwner_mem hS hcap hs hnd z
    exact ⟨Quotient.mk _ ⟨p, hp⟩, Quotient.sound (h.sameCurve_of_markOwner_eq hS hcap hs hnd
      ((hx ⟨p, hp⟩).trans e.symm))⟩

/-- **The pushed end ball has Euler characteristic one.** -/
theorem eulerChar_capRun : (h.capRun hS hcap hs).eulerChar = 1 := by
  have h₁ := four_mul_openEuler (P := h.capRun hS hcap hs) (A := fun _ => True)
    fun _ => Iff.rfl
  have h₂ := four_mul_openEuler (P := P) (A := U) h.arc
  rw [openEuler_eq_eulerChar_self, h.card_interior_capRun hS hcap hs,
    h.card_gluedSides_capRun hS hcap hs, h.card_curves_capRun hS hcap hs hnd] at h₁
  rw [h.openEuler_eq] at h₂
  omega

/-- **The pushed end ball is connected.** -/
theorem isConnected_capRun : (h.capRun hS hcap hs).IsConnected := by
  set T := h.capRun hS hcap hs
  let R : Setoid (Point T.count) :=
    Relation.EqvGen.setoid fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have hle : circleSetoid T.arc T.flipPoint ≤ R :=
    circleSetoid_le (fun x => Relation.EqvGen.rel _ _ (Or.inl rfl))
      fun x => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have hown : ∀ {x y : Point T.count}, P.markOwner K x = P.markOwner K y → R x y :=
    fun e => hle (h.sameCurve_of_markOwner_eq hS hcap hs hnd e)
  have hstep : ∀ p q, Relation.EqvGen (P.IsPieceStep U) p q → ∀ x y : Point T.count,
      P.markOwner K x = some ⟦p⟧ → P.markOwner K y = some ⟦q⟧ → R x y := by
    intro p q hpq
    suffices key : (U p ↔ U q) ∧ (U p → ∀ x y : Point T.count, P.markOwner K x = some ⟦p⟧ →
        P.markOwner K y = some ⟦q⟧ → R x y) from fun x y hx hy => by
      by_cases hp : U p
      · exact key.2 hp x y hx hy
      · obtain ⟨r, hr, e⟩ := h.markOwner_mem hS hcap hs hnd x
        refine absurd ?_ hp
        rw [e] at hx
        exact (Iff.of_eq (circleSetoid_le (r := Setoid.ker U)
          (fun u => propext (h.arc u).symm) (fun u => propext (h.flip u).symm)
          (Quotient.exact (Option.some.inj hx)))).1 hr
    induction hpq with
    | rel p q e =>
      obtain ⟨hp, hq, e⟩ := e
      refine ⟨iff_of_true hp hq, fun _ x y hx hy => ?_⟩
      rcases e with rfl | rfl | rfl
      · exact hown (hx.trans (hy.trans (congrArg some
          (Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ p))))).symm)
      · exact hown (hx.trans (hy.trans (congrArg some
          (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ p))))).symm)
      by_cases hk : C.kind p.1 = .glued
      swap
      · exact hown (hx.trans (by rw [hy, P.gluePoint_eq_self hk]))
      suffices key : ∀ r, P.IsLowerPoint s b U r → C.kind r.1 = .glued → U (P.gluePoint r) →
          ∃ z, P.markOwner K z = some ⟦r⟧ ∧
            P.markOwner K (T.gluePoint z) = some ⟦P.gluePoint r⟧ by
        by_cases hb : s p = b
        · obtain ⟨z, hz, hz'⟩ := key p ⟨hp, hb⟩ hk hq
          exact Setoid.trans' R (hown (hx.trans hz.symm)) (Setoid.trans' R
            (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) (hown (hz'.trans hy.symm)))
        · obtain ⟨z, hz, hz'⟩ := key (P.gluePoint p) ⟨hq, by
            rw [hs.glue _ hk]
            revert hb
            cases s p <;> cases b <;> simp⟩ (by rw [fst_gluePoint, C.kind_glue, hk])
            (by rwa [P.gluePoint_gluePoint])
          rw [P.gluePoint_gluePoint] at hz'
          exact Setoid.trans' R (hown (hx.trans hz'.symm)) (Setoid.trans' R
            (Setoid.symm' R (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))))
            (hown (hz.trans hy.symm)))
      intro r hr hk hg
      obtain ⟨u, hm⟩ : ∃ u, P.IsSideMark s b K U r u := by
        by_cases hb : P.capBand s b K U ((C.cut P).next (cutEquiv P (.along r)))
        · exact ⟨_, Or.inr ⟨hb, rfl⟩⟩
        · exact ⟨_, Or.inl ⟨hb, rfl⟩⟩
      obtain ⟨hu, hku⟩ := h.bandEndTail_of_isSideMark hS hcap hs hr hk hg hm
      obtain ⟨h₁, h₂⟩ := h.cutOwner_glue_of_isSideMark hS hcap hs hr hk hg hm
      set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
      refine ⟨tailPoint hu, (congrArg (P.cutOwner K) (markEnd_tailPoint hu)).trans h₁, ?_⟩
      have eg : T.gluePoint (tailPoint hu) = headPoint ((H.head_glue hku).2 hu) :=
        reversePoint_tailPoint _ _ _ ((PatternedComplex.glue_ne_iff _ _).2 hku) hu _
      erw [eg]
      refine (congrArg (P.cutOwner K) (markEnd_headPoint ((H.head_glue hku).2 hu))).trans ?_
      have hW : u ∉ P.frontierRegions K U := fun hW => by
        rw [kind_unglue_of_mem _ hW] at hku
        cases hku
      rw [glue_unglue, if_neg hW]
      exact h₂
    | refl => exact ⟨Iff.rfl, fun _ x y hx hy => hown (hx.trans hy.symm)⟩
    | symm p q _ ih =>
      exact ⟨ih.1.symm, fun hq x y hx hy => Setoid.symm' R (ih.2 (ih.1.2 hq) y x hy hx)⟩
    | trans p q r _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hp x y hx hy => ?_⟩
      obtain ⟨z, hz⟩ := h.exists_markOwner_eq hS hcap hs hnd (ih.1.1 hp)
      exact Setoid.trans' R (ih.2 hp x z hx hz) (ih'.2 (ih.1.1 hp) z y hz hy)
  intro x y
  obtain ⟨p, hp, ex⟩ := h.markOwner_mem hS hcap hs hnd x
  obtain ⟨q, hq, ey⟩ := h.markOwner_mem hS hcap hs hnd y
  exact hstep p q (h.connected p q hp hq) x y ex ey

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

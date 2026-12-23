/-
Band discs of the double of a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimLeaf

/-!
# Band discs of a double

A band disc of the double of a two-sided surface lies in one copy. Either all its upper gaps are
the gaps between the copies, which are parallel, or all are gaps of the surface, and then it is a
band disc of the surface. So the band discs of the double run parallel when those of the surface
do.

## Main results

* `PatternedComplex.Pattern.IsDouble.isBandDisc_comp_copyAt`.
* `PatternedComplex.Pattern.IsDouble.hasParallelAbove_of_isBandDisc`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- Sets that match have as many classes. -/
private theorem card_quotient_comap_eq {α β : Type*} {e : α → β} (he : Function.Injective e)
    {S : α → Prop} {S' : β → Prop} (hS : ∀ x, S' (e x) ↔ S x) (hrange : ∀ y, S' y → ∃ x, e x = y)
    {r : Setoid α} {r' : Setoid β} (hr : ∀ x y, r' (e x) (e y) ↔ r x y) :
    Nat.card (Quotient (r'.comap (Subtype.val : {y // S' y} → β))) =
      Nat.card (Quotient (r.comap (Subtype.val : {x // S x} → α))) := by
  let E : {x // S x} ≃ {y // S' y} := Equiv.ofBijective (fun x => ⟨e x.1, (hS x.1).2 x.2⟩)
    ⟨fun x y hxy => Subtype.ext (he (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx⟩ := hrange y.1 y.2
      exact ⟨⟨x, (hS x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  exact (Nat.card_congr (Quotient.congr E fun x y => (hr x.1 y.1).symm)).symm

/-- Sets that match have as many members. -/
private theorem card_subtype_eq {α β : Type*} {e : α → β} (he : Function.Injective e)
    {S : α → Prop} {S' : β → Prop} (hS : ∀ x, S' (e x) ↔ S x)
    (hrange : ∀ y, S' y → ∃ x, e x = y) :
    Nat.card {y // S' y} = Nat.card {x // S x} :=
  (Nat.card_congr (Equiv.ofBijective
    (fun x : {x // S x} => (⟨e x.1, (hS x.1).2 x.2⟩ : {y // S' y}))
    ⟨fun x y hxy => Subtype.ext (he (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx⟩ := hrange y.1 y.2
      exact ⟨⟨x, (hS x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩)).symm

namespace PatternedComplex.Pattern.IsDouble

variable {C : PatternedComplex} {P Q : C.Pattern} (h : Q.IsDouble P) {s : Point P.count → Bool}
include h

/-- The point under a point of the double. -/
def below (q : Point Q.count) : Point P.count :=
  ⟨q.1, ⟨q.2.1 / 2, by have := q.2.2; have := h.count q.1; omega⟩⟩

/-- A first copy is over its point. -/
theorem below_lower (p : Point P.count) : h.below (h.lower p) = p :=
  Point.ext_val rfl (show 2 * p.2.1 / 2 = p.2.1 by omega)

/-- A second copy is over its point. -/
theorem below_upper (p : Point P.count) : h.below (h.upper p) = p :=
  Point.ext_val rfl (show (2 * p.2.1 + 1) / 2 = p.2.1 by omega)

/-- Seen from the glued region the first copy is the second. -/
theorem gluePoint_lower {p : Point P.count} (hk : C.kind p.1 = .glued) :
    Q.gluePoint (h.lower p) = h.upper (P.gluePoint p) := by
  have hk' : C.kind (P.gluePoint p).1 = .glued := by
    rw [P.fst_gluePoint, C.kind_glue]
    exact hk
  conv_lhs => rw [← P.gluePoint_gluePoint p, ← h.gluePoint_upper hk', Q.gluePoint_gluePoint]

/-- Arcs of the double lie over arcs. -/
theorem below_arc (q : Point Q.count) : h.below (Q.arc q) = P.arc (h.below q) := by
  rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩ <;>
    simp [h.arc_lower, h.arc_upper, h.below_lower, h.below_upper]

/-- Points seen from the other end lie over such points. -/
theorem below_flipPoint (q : Point Q.count) :
    h.below (Q.flipPoint q) = P.flipPoint (h.below q) := by
  rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩ <;>
    simp [h.flipPoint_lower, h.flipPoint_upper, h.below_lower, h.below_upper]

/-- Points seen from the glued region lie over such points. -/
theorem below_gluePoint (q : Point Q.count) :
    h.below (Q.gluePoint q) = P.gluePoint (h.below q) := by
  by_cases hk : C.kind q.1 = .glued
  · rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · rw [h.gluePoint_lower hk, h.below_upper, h.below_lower]
    · rw [h.gluePoint_upper hk, h.below_lower, h.below_upper]
  · rw [Q.gluePoint_eq_self hk, P.gluePoint_eq_self (p := h.below q) hk]

variable (s) in
/-- The copy of a point on one side of the surface. -/
def copyAt (σ : Bool) (p : Point P.count) : Point Q.count :=
  if s p = σ then h.upper p else h.lower p

/-- A copy is over its point. -/
theorem below_copyAt (σ : Bool) (p : Point P.count) : h.below (h.copyAt s σ p) = p := by
  unfold copyAt
  split <;> simp [h.below_upper, h.below_lower]

/-- The copies on one side follow the arcs. -/
theorem arc_copyAt (hs : P.IsCoorientation s) (σ : Bool) (p : Point P.count) :
    Q.arc (h.copyAt s σ p) = h.copyAt s σ (P.arc p) := by
  unfold copyAt
  rw [hs.arc]
  cases s p <;> cases σ <;> simp [h.arc_upper, h.arc_lower]

/-- The copies on one side follow the flips. -/
theorem flipPoint_copyAt (hs : P.IsCoorientation s) (σ : Bool) (p : Point P.count) :
    Q.flipPoint (h.copyAt s σ p) = h.copyAt s σ (P.flipPoint p) := by
  unfold copyAt
  rw [hs.flip]
  cases s p <;> cases σ <;> simp [h.flipPoint_upper, h.flipPoint_lower]

/-- The copies on one side follow the glue. -/
theorem gluePoint_copyAt (hs : P.IsCoorientation s) (σ : Bool) (p : Point P.count) :
    Q.gluePoint (h.copyAt s σ p) = h.copyAt s σ (P.gluePoint p) := by
  by_cases hk : C.kind p.1 = .glued
  · unfold copyAt
    rw [hs.glue p hk]
    cases s p <;> cases σ <;> simp [h.gluePoint_upper hk, h.gluePoint_lower hk]
  · rw [P.gluePoint_eq_self hk, Q.gluePoint_eq_self (by unfold copyAt; split <;> exact hk)]

/-- A map of the copy keeps the copy. -/
theorem mem_range_copyAt_iff (σ : Bool) {f : Point P.count → Point P.count}
    {g : Point Q.count → Point Q.count} (hg : ∀ q, g (g q) = q)
    (hfg : ∀ p, g (h.copyAt s σ p) = h.copyAt s σ (f p)) (q : Point Q.count) :
    g q ∈ Set.range (h.copyAt s σ) ↔ q ∈ Set.range (h.copyAt s σ) := by
  refine ⟨fun ⟨p, hp⟩ => ⟨f p, ?_⟩, fun ⟨p, hp⟩ => ⟨f p, ?_⟩⟩
  · rw [← hfg, hp, hg]
  · rw [← hfg, hp]

/-- The circle round a point of a copy stays in the copy, over the circle round the point. -/
theorem circleSetoid_copyAt_iff (hs : P.IsCoorientation s) {σ : Bool} {p : Point P.count}
    {q : Point Q.count} :
    circleSetoid Q.flipPoint Q.gluePoint (h.copyAt s σ p) q ↔
      ∃ r, h.copyAt s σ r = q ∧ circleSetoid P.flipPoint P.gluePoint p r := by
  refine ⟨fun hq => ?_, fun ⟨r, hr, hpr⟩ => hr ▸ circleSetoid_map (h.copyAt s σ)
    (fun x => (h.flipPoint_copyAt hs σ x).symm) (fun x => (h.gluePoint_copyAt hs σ x).symm) hpr⟩
  have hmem : q ∈ Set.range (h.copyAt s σ) := (Iff.of_eq (circleSetoid_le
    (r := Setoid.ker fun x => x ∈ Set.range (h.copyAt s σ))
    (fun x => propext (h.mem_range_copyAt_iff σ Q.flipPoint_flipPoint
      (h.flipPoint_copyAt hs σ) x).symm)
    (fun x => propext (h.mem_range_copyAt_iff σ Q.gluePoint_gluePoint
      (h.gluePoint_copyAt hs σ) x).symm) hq)).1 ⟨p, rfl⟩
  obtain ⟨r, rfl⟩ := hmem
  refine ⟨r, rfl, ?_⟩
  have := circleSetoid_map h.below h.below_flipPoint h.below_gluePoint hq
  rwa [h.below_copyAt, h.below_copyAt] at this

/-- The circle along the curve of a point of a copy stays in the copy. -/
theorem sameCurve_copyAt_iff (hs : P.IsCoorientation s) {σ : Bool} {p : Point P.count}
    {q : Point Q.count} :
    Q.SameCurve (h.copyAt s σ p) q ↔ ∃ r, h.copyAt s σ r = q ∧ P.SameCurve p r := by
  refine ⟨fun hq => ?_, fun ⟨r, hr, hpr⟩ => hr ▸ circleSetoid_map (h.copyAt s σ)
    (fun x => (h.arc_copyAt hs σ x).symm) (fun x => (h.flipPoint_copyAt hs σ x).symm) hpr⟩
  have hmem : q ∈ Set.range (h.copyAt s σ) := (Iff.of_eq (circleSetoid_le
    (r := Setoid.ker fun x => x ∈ Set.range (h.copyAt s σ))
    (fun x => propext (h.mem_range_copyAt_iff σ Q.arc_arc (h.arc_copyAt hs σ) x).symm)
    (fun x => propext (h.mem_range_copyAt_iff σ Q.flipPoint_flipPoint
      (h.flipPoint_copyAt hs σ) x).symm) hq)).1 ⟨p, rfl⟩
  obtain ⟨r, rfl⟩ := hmem
  refine ⟨r, rfl, ?_⟩
  have := circleSetoid_map h.below h.below_arc h.below_flipPoint hq
  rwa [h.below_copyAt, h.below_copyAt] at this

/-- A copy has the dart of its point. -/
theorem fst_copyAt (σ : Bool) (p : Point P.count) : (h.copyAt s σ p).1 = p.1 := by
  unfold copyAt
  split <;> rfl

/-- A copy has the type of its point. -/
theorem curveType_copyAt (hs : P.IsCoorientation s) (σ : Bool) (p : Point P.count) :
    Q.curveType (h.copyAt s σ p) = P.curveType p := by
  classical
  ext z
  simp only [curveType, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    h.sameCurve_copyAt_iff hs]
  constructor
  · rintro ⟨_, ⟨r, rfl, hr⟩, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [h.arc_copyAt hs, h.fst_copyAt, h.fst_copyAt]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨_, ⟨r, rfl, hr⟩, ?_⟩
    rw [h.arc_copyAt hs, h.fst_copyAt, h.fst_copyAt]

/-- Both copies have the type of the point. -/
theorem curveType_eq_below (hs : P.IsCoorientation s) (q : Point Q.count) :
    Q.curveType q = P.curveType (h.below q) := by
  rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
  · rw [h.below_lower, ← h.curveType_copyAt hs (!s p) p]
    simp [copyAt]
  · rw [h.below_upper, ← h.curveType_copyAt hs (s p) p]
    simp [copyAt]

/-- The gap after a second copy is outside the copies. -/
theorem place_upper (p : Point P.count) : (h.upper p).place = h.outerGap p.place :=
  Place.ext_val rfl (show 2 * p.2.1 + 1 + 1 = 2 * (p.2.1 + 1) by ring)

/-- The gap before a first copy is outside the copies. -/
theorem gapBefore_lower (p : Point P.count) :
    Q.gapBefore (h.lower p) = h.outerGap (P.gapBefore p) :=
  Place.ext_val rfl rfl

/-- The gaps outside the copies tell the gaps of the surface apart. -/
theorem outerGap_injective : Function.Injective h.outerGap := fun x y e => by
  refine Place.ext_val (congrArg (fun z : Place Q.count => z.1) e) ?_
  have := congrArg (fun z : Place Q.count => (z.2 : ℕ)) e
  simp only [outerGap] at this
  omega

/-- A strip of the double outside the copies is one of the surface. -/
theorem isStrip_of_outerGap {x : Place P.count} (hx : Q.IsStrip (h.outerGap x)) :
    P.IsStrip x := by
  obtain ⟨a, b, ha, hb, hd, hn⟩ := hx
  rcases h.eq_lower_or_upper a with ⟨a', rfl | rfl⟩
  · exact absurd (ha.symm.trans (h.place_lower a')) (h.outerGap_ne_innerGap x a')
  rcases h.eq_lower_or_upper b with ⟨b', rfl | rfl⟩
  swap
  · exact absurd (hb.symm.trans (h.gapBefore_upper b')) (h.outerGap_ne_innerGap x b')
  rw [h.place_upper] at ha
  rw [h.gapBefore_lower] at hb
  rw [h.arc_lower, h.arc_upper] at hd hn
  refine ⟨a', b', h.outerGap_injective ha, h.outerGap_injective hb, hd, ?_⟩
  simp only [lower, upper] at hn
  omega

/-- **The upper gap of a copy**: outside the copies exactly when the surface is turned away from
the other copy. -/
theorem upperGap_copyAt (t : Point Q.count → Bool) (σ : Bool) (p : Point P.count) :
    Q.upperGap t (h.copyAt s σ p) = if (s p = σ ↔ t (h.copyAt s σ p) = true)
      then h.outerGap (P.upperGap (t ∘ h.copyAt s σ) p) else h.innerGap p := by
  simp only [upperGap, Function.comp_apply]
  unfold copyAt
  by_cases hσ : s p = σ
  · simp only [if_pos hσ]
    cases ht : t (h.upper p) <;> simp [hσ, h.gapBefore_upper, h.place_upper]
  · simp only [if_neg hσ]
    cases ht : t (h.lower p) <;> simp [hσ, h.gapBefore_lower, h.place_lower]

/-- **A coorientation of the double coorients each copy.** -/
theorem isCoorientation_comp_copyAt (hs : P.IsCoorientation s) {t : Point Q.count → Bool}
    (ht : Q.IsCoorientation t) (σ : Bool) : P.IsCoorientation (t ∘ h.copyAt s σ) where
  flip p := by simp only [Function.comp_apply, ← h.flipPoint_copyAt hs, ht.flip]
  arc p := by simp only [Function.comp_apply, ← h.arc_copyAt hs, ht.arc]
  glue p hp := by
    simp only [Function.comp_apply, ← h.gluePoint_copyAt hs]
    exact ht.glue _ (by rwa [h.fst_copyAt])

/-- The copies on one side tell the points apart. -/
theorem copyAt_injective (σ : Bool) : Function.Injective (h.copyAt s σ) := fun a b hab => by
  have := congrArg h.below hab
  rwa [h.below_copyAt, h.below_copyAt] at this

/-- A copy is inner exactly when its point is, within the copy. -/
theorem isInner_copyAt_iff (hs : P.IsCoorientation s) {σ : Bool} (A : Point Q.count → Prop)
    (p : Point P.count) :
    Q.IsInner A (h.copyAt s σ p) ↔ P.IsInner (fun x => A (h.copyAt s σ x)) p :=
  ⟨fun hp r hr => hp _ ((h.circleSetoid_copyAt_iff hs).2 ⟨r, rfl, hr⟩), fun hp q hq => by
    obtain ⟨r, rfl, hr⟩ := (h.circleSetoid_copyAt_iff hs).1 hq
    exact hp r hr⟩

/-- **A set of one copy has the Euler number of its set of points.** -/
theorem openEuler_comp_copyAt (hs : P.IsCoorientation s) {σ : Bool} {A : Point Q.count → Prop}
    (hin : ∀ q, A q → q ∈ Set.range (h.copyAt s σ)) :
    P.openEuler (fun p => A (h.copyAt s σ p)) = Q.openEuler A := by
  set e := h.copyAt s σ with he_def
  set A' : Point P.count → Prop := fun p => A (e p) with hA'
  have he : Function.Injective e := h.copyAt_injective σ
  have hInner : ∀ p, Q.IsInner A (e p) ↔ P.IsInner A' p := h.isInner_copyAt_iff hs A
  have harc : ∀ p, Q.arc (e p) = e (P.arc p) := h.arc_copyAt hs σ
  have hflip : ∀ p, Q.flipPoint (e p) = e (P.flipPoint p) := h.flipPoint_copyAt hs σ
  have hglue : ∀ p, Q.gluePoint (e p) = e (P.gluePoint p) := h.gluePoint_copyAt hs σ
  have hkind : ∀ p, C.kind (e p).1 = C.kind p.1 := fun p => by rw [he_def, h.fst_copyAt]
  have hgl : ∀ p, (∀ r, circleSetoid P.flipPoint P.gluePoint p r → C.kind r.1 = .glued) ↔
      ∀ q, circleSetoid Q.flipPoint Q.gluePoint (e p) q → C.kind q.1 = .glued := fun p =>
    ⟨fun hp q hq => by
      obtain ⟨r, rfl, hr⟩ := (h.circleSetoid_copyAt_iff hs).1 hq
      rw [← he_def, hkind]
      exact hp r hr,
    fun hp r hr => hkind r ▸ hp _ ((h.circleSetoid_copyAt_iff hs).2 ⟨r, rfl, hr⟩)⟩
  simp only [openEuler]
  rw [card_quotient_comap_eq he
      (S := fun p => A' p ∧ P.IsInner A' p ∧
        ∀ r, circleSetoid P.flipPoint P.gluePoint p r → C.kind r.1 = .glued)
      (r := circleSetoid P.flipPoint P.gluePoint)
      (fun p => by simp only [hA', hInner, hgl]) (fun q hq => hin q hq.1)
      fun a b => ⟨fun hab => by
        obtain ⟨r, hr, hr'⟩ := (h.circleSetoid_copyAt_iff hs).1 hab
        exact he hr ▸ hr',
        fun hab => (h.circleSetoid_copyAt_iff hs).2 ⟨b, rfl, hab⟩⟩,
    card_quotient_comap_eq he
      (S := fun p => A' p ∧ C.kind p.1 = .glued ∧ A' (P.gluePoint p))
      (r := circleSetoid P.arc P.gluePoint)
      (fun p => by simp only [hA', hkind, hglue]) (fun q hq => hin q hq.1)
      fun a b => ⟨fun hab => by
        have := circleSetoid_map h.below h.below_arc h.below_gluePoint hab
        rwa [he_def, h.below_copyAt, h.below_copyAt] at this,
        fun hab => circleSetoid_map e (fun x => (harc x).symm) (fun x => (hglue x).symm) hab⟩,
    card_quotient_comap_eq he (S := A') (r := circleSetoid P.arc P.flipPoint)
      (fun _ => Iff.rfl) (fun q hq => hin q hq)
      fun a b => ⟨fun hab => by
        have := circleSetoid_map h.below h.below_arc h.below_flipPoint hab
        rwa [he_def, h.below_copyAt, h.below_copyAt] at this,
        fun hab => circleSetoid_map e (fun x => (harc x).symm) (fun x => (hflip x).symm) hab⟩]

/-- A piece of one copy is one piece of its points. -/
theorem connected_comp_copyAt {σ : Bool} {A : Point Q.count → Prop}
    (hin : ∀ q, A q → q ∈ Set.range (h.copyAt s σ))
    (hconn : ∀ a b, A a → A b → Relation.EqvGen (Q.IsPieceStep A) a b) {p q : Point P.count}
    (hp : A (h.copyAt s σ p)) (hq : A (h.copyAt s σ q)) :
    Relation.EqvGen (P.IsPieceStep fun x => A (h.copyAt s σ x)) p q := by
  set e := h.copyAt s σ with he_def
  set A' : Point P.count → Prop := fun p => A (e p) with hA'
  have hback : ∀ q, A q → e (h.below q) = q := fun q hq => by
    obtain ⟨r, rfl⟩ := hin q hq
    rw [he_def, h.below_copyAt]
  have key : ∀ a b, Relation.EqvGen (Q.IsPieceStep A) a b →
      Relation.EqvGen (P.IsPieceStep A') (h.below a) (h.below b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨ha, hb, hstep⟩ := hab
      refine .rel _ _ ⟨?_, ?_, ?_⟩
      · show A (e (h.below a))
        rwa [hback a ha]
      · show A (e (h.below b))
        rwa [hback b hb]
      · rcases hstep with rfl | rfl | rfl
        · exact .inl (h.below_arc a)
        · exact .inr (.inl (h.below_flipPoint a))
        · exact .inr (.inr (h.below_gluePoint a))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  have := key _ _ (hconn _ _ hp hq)
  rwa [he_def, h.below_copyAt, h.below_copyAt] at this

/-- **A band disc of the double turned away from the other copy is one of the surface.** -/
theorem isBandDisc_comp_copyAt (hs : P.IsCoorientation s) {t : Point Q.count → Bool}
    (ht : Q.IsCoorientation t) {σ : Bool}
    {A : Point Q.count → Prop} (hA : Q.IsBandDisc t A)
    (hin : ∀ q, A q → q ∈ Set.range (h.copyAt s σ))
    (hout : ∀ p, A (h.copyAt s σ p) → (s p = σ ↔ t (h.copyAt s σ p) = true)) :
    P.IsBandDisc (t ∘ h.copyAt s σ) fun p => A (h.copyAt s σ p) := by
  set e := h.copyAt s σ with he_def
  set A' : Point P.count → Prop := fun p => A (e p) with hA'
  have he : Function.Injective e := h.copyAt_injective σ
  have hup : ∀ p, A' p → Q.upperGap t (e p) = h.outerGap (P.upperGap (t ∘ e) p) := fun p hp => by
    rw [he_def, h.upperGap_copyAt t σ p, if_pos (hout p hp)]
  have hInner : ∀ p, Q.IsInner A (e p) ↔ P.IsInner A' p := h.isInner_copyAt_iff hs A
  have hRim : ∀ p, P.IsRim A' p → Q.IsRim A (e p) := fun p ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ =>
    ⟨⟨e a, (h.circleSetoid_copyAt_iff hs).2 ⟨a, rfl, ha⟩, ha'⟩, e b,
      (h.circleSetoid_copyAt_iff hs).2 ⟨b, rfl, hb⟩, hb'⟩
  have hRim' : ∀ p, Q.IsRim A (e p) → P.IsRim A' p := fun p ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ => by
    obtain ⟨a₀, rfl, hpa⟩ := (h.circleSetoid_copyAt_iff hs).1 ha
    obtain ⟨b₀, rfl, hpb⟩ := (h.circleSetoid_copyAt_iff hs).1 hb
    exact ⟨⟨a₀, hpa, ha'⟩, b₀, hpb, hb'⟩
  have harc : ∀ p, Q.arc (e p) = e (P.arc p) := h.arc_copyAt hs σ
  have hflip : ∀ p, Q.flipPoint (e p) = e (P.flipPoint p) := h.flipPoint_copyAt hs σ
  have hglue : ∀ p, Q.gluePoint (e p) = e (P.gluePoint p) := h.gluePoint_copyAt hs σ
  have hkind : ∀ p, C.kind (e p).1 = C.kind p.1 := fun p => by rw [he_def, h.fst_copyAt]
  have hback : ∀ q, A q → e (h.below q) = q := fun q hq => by
    obtain ⟨r, rfl⟩ := hin q hq
    rw [he_def, h.below_copyAt]
  have hfront : ∀ p, P.IsFrontier A' p ↔ Q.IsFrontier A (e p) := fun p => by
    simp only [IsFrontier, hA', hglue]
  refine ⟨fun p => ?_, fun p => ?_, ?_, fun p q hp hq => ?_, ?_, fun p hp => ?_,
    fun p q hp hq heq => ?_, ?_⟩
  · show A (e (P.arc p)) ↔ A (e p)
    rw [← harc]
    exact hA.arc _
  · show A (e (P.flipPoint p)) ↔ A (e p)
    rw [← hflip]
    exact hA.flip _
  · obtain ⟨q, hq⟩ := hA.exists_frontier
    exact ⟨h.below q, (hfront _).2 ((hback q hq.1).symm ▸ hq)⟩
  · exact h.connected_comp_copyAt hin hA.connected hp hq
  · exact (h.openEuler_comp_copyAt hs hin).trans hA.openEuler_eq
  · have := hA.strip _ ((hfront p).1 hp)
    rw [hup p hp.1] at this
    exact h.isStrip_of_outerGap this
  · obtain ⟨a, hap, ha⟩ := hp.1
    have hco : P.IsCoorientation (t ∘ e) := h.isCoorientation_comp_copyAt hs ht σ
    have hconst : (s p = σ ↔ (t ∘ e) p = true) ↔ (s a = σ ↔ (t ∘ e) a = true) :=
      Iff.of_eq (circleSetoid_le (r := Setoid.ker fun x => (s x = σ ↔ (t ∘ e) x = true))
        (fun x => propext (by
          show (s x = σ ↔ (t ∘ e) x = true) ↔
            (s (P.flipPoint x) = σ ↔ (t ∘ e) (P.flipPoint x) = true)
          rw [hs.flip, hco.flip]
          cases s x <;> cases σ <;> cases (t ∘ e) x <;> simp))
        (fun x => propext (by
          show (s x = σ ↔ (t ∘ e) x = true) ↔
            (s (P.gluePoint x) = σ ↔ (t ∘ e) (P.gluePoint x) = true)
          by_cases hk : C.kind x.1 = .glued
          · rw [hs.glue x hk, hco.glue x hk]
            cases s x <;> cases σ <;> cases (t ∘ e) x <;> simp
          · rw [P.gluePoint_eq_self hk])) hap)
    refine he (hA.apart _ _ (hRim p hp) hq ?_)
    rw [hup q hq, he_def, h.upperGap_copyAt t σ p, ← he_def,
      if_pos (show (s p = σ ↔ t (e p) = true) from hconst.2 (hout a ha)), heq]
  · refine le_of_eq_of_le ?_ hA.crossings_le
    simp only [lakeEnds, innerMarks]
    rw [card_subtype_eq he (S := fun p => A' p ∧ C.kind p.1 = .lake ∧ P.IsRim A' p)
        (fun p => by
          simp only [hA', hkind]
          exact and_congr_right' (and_congr_right' ⟨hRim' p, hRim p⟩)) (fun q hq => hin q hq.1),
      card_subtype_eq he
        (S := fun p => A' p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A' p)
        (fun p => by
          show A (e p) ∧ _ ↔ A (e p) ∧ _
          rw [show (e p).1 = p.1 from h.fst_copyAt σ p, hInner])
        (fun q hq => hin q hq.1)]

/-- **The band discs of a double run parallel above** when those of the surface do. -/
theorem hasParallelAbove_of_isBandDisc (hs : P.IsCoorientation s)
    (hpar : ∀ s', P.IsCoorientation s' → ∀ A, P.IsBandDisc s' A →
      ∀ p, A p → P.HasParallelAbove s' p)
    {t : Point Q.count → Bool} (ht : Q.IsCoorientation t) {A : Point Q.count → Prop}
    (hA : Q.IsBandDisc t A) {q : Point Q.count} (hq : A q) : Q.HasParallelAbove t q := by
  obtain ⟨σ, p, rfl⟩ : ∃ σ p, h.copyAt s σ p = q := by
    rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · exact ⟨!s p, p, by simp [copyAt]⟩
    · exact ⟨s p, p, by simp [copyAt]⟩
  have key : ∀ a b, Relation.EqvGen (Q.IsPieceStep A) a b →
      (a ∈ Set.range (h.copyAt s σ) ↔ b ∈ Set.range (h.copyAt s σ)) ∧
        ((s (h.below a) = σ ↔ t a = true) ↔ (s (h.below b) = σ ↔ t b = true)) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨-, -, rfl | rfl | rfl⟩ := hab
      · refine ⟨(h.mem_range_copyAt_iff σ Q.arc_arc (h.arc_copyAt hs σ) a).symm, ?_⟩
        rw [h.below_arc, hs.arc, ht.arc]
        cases s (h.below a) <;> cases σ <;> cases t a <;> simp
      · refine ⟨(h.mem_range_copyAt_iff σ Q.flipPoint_flipPoint
          (h.flipPoint_copyAt hs σ) a).symm, ?_⟩
        rw [h.below_flipPoint, hs.flip, ht.flip]
        cases s (h.below a) <;> cases σ <;> cases t a <;> simp
      · refine ⟨(h.mem_range_copyAt_iff σ Q.gluePoint_gluePoint
          (h.gluePoint_copyAt hs σ) a).symm, ?_⟩
        by_cases hk : C.kind a.1 = .glued
        · rw [h.below_gluePoint, hs.glue (h.below a) hk, ht.glue a hk]
          cases s (h.below a) <;> cases σ <;> cases t a <;> simp
        · rw [Q.gluePoint_eq_self hk]
    | refl a => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans a b c _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  by_cases hout : s p = σ ↔ t (h.copyAt s σ p) = true
  · have hin : ∀ r, A r → r ∈ Set.range (h.copyAt s σ) := fun r hr =>
      (key _ _ (hA.connected _ _ hq hr)).1.1 ⟨p, rfl⟩
    have hall : ∀ r, A (h.copyAt s σ r) → (s r = σ ↔ t (h.copyAt s σ r) = true) := fun r hr => by
      have := (key _ _ (hA.connected _ _ hq hr)).2
      rw [h.below_copyAt, h.below_copyAt] at this
      exact this.1 hout
    have hco := h.isCoorientation_comp_copyAt hs ht σ
    obtain ⟨r, hrp, hr, hty⟩ := hpar _ hco _ (h.isBandDisc_comp_copyAt hs ht hA hin hall) p hq
    have hgap := h.upperGap_copyAt (s := s) t σ p
    rw [if_pos hout] at hgap
    rcases hr with hr | hr
    · refine ⟨h.upper r, fun e => hrp ?_, .inl (by rw [h.place_upper, hr, hgap]), ?_⟩
      · simpa [h.below_upper, h.below_copyAt] using congrArg h.below e
      · rw [h.curveType_eq_below hs, h.below_upper, hty, h.curveType_copyAt hs]
    · refine ⟨h.lower r, fun e => hrp ?_, .inr (by rw [h.gapBefore_lower, hr, hgap]), ?_⟩
      · simpa [h.below_lower, h.below_copyAt] using congrArg h.below e
      · rw [h.curveType_eq_below hs, h.below_lower, hty, h.curveType_copyAt hs]
  · refine hasParallelAbove_of_isParallelGap ?_
    rw [h.upperGap_copyAt t σ p, if_neg hout]
    exact h.isParallelGap_innerGap p

end PatternedComplex.Pattern.IsDouble

end NormalSurfaces.Knottedness

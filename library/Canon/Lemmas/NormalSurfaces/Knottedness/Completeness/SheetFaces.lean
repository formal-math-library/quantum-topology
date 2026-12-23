/-
Discs of faces on one side of a sheet are open discs of its curves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PlanarSubdisc

/-!
# Faces of a sheet and curves

On one side of a two-sided surface the new lakes of the cut are a map whose darts are the points
with one sign: `arc ∘ flip` goes round the face of a curve and `glue ∘ arc` crosses an edge. When
a disc of faces of some planar map looks like a set of whole curves in this way, with glued sides
outside it only where the set has its frontier, the set is connected and has open Euler
characteristic one, as a band disc asks.

## Main results

* `PatternedComplex.Pattern.openEuler_of_faceDisc`, `isPieceStep_of_faceDisc`.
* `PatternedComplex.Pattern.openEuler_eq_card_faces`: the count of such a map.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop} {X : Type*} {a b : Perm X} {H : X → Prop}
  {φ : X → Point P.count} {c : Bool}

/-- Through a disc of faces the curves are connected inside their set. -/
theorem isPieceStep_of_faceDisc (hs : P.IsCoorientation s) (harc : ∀ p, A (P.arc p) ↔ A p)
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) (hHa : ∀ x, H (a x) ↔ H x)
    (hjoin : ∀ x y, H x → H y → faceJoinSetoid a b H x y)
    (hφ : ∀ p, (A p ∧ s p = c) ↔ ∃ x, H x ∧ φ x = p)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    {p q : Point P.count} (hp : A p) (hq : A q) :
    Relation.EqvGen (P.IsPieceStep A) p q := by
  have hA : ∀ x, H x → A (φ x) := fun x hx => ((hφ _).2 ⟨x, hx, rfl⟩).1
  have key : ∀ x y, faceJoinSetoid a b H x y →
      (H x ↔ H y) ∧ (H x → Relation.EqvGen (P.IsPieceStep A) (φ x) (φ y)) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨hxy, rfl | rfl⟩ := h
      · refine ⟨(hHa x).symm, fun hx => ?_⟩
        rw [hφa x hx]
        exact .trans _ (P.flipPoint (φ x)) _
          (.rel _ _ ⟨hA x hx, (hflip _).2 (hA x hx), .inr (.inl rfl)⟩)
          (.rel _ _ ⟨(hflip _).2 (hA x hx), (harc _).2 ((hflip _).2 (hA x hx)), .inl rfl⟩)
      · refine ⟨hxy, fun hx => ?_⟩
        have hbx := hxy.1 hx
        have hAb := hA _ hbx
        rw [(hφb x hx hbx).2] at hAb ⊢
        exact .trans _ (P.arc (φ x)) _
          (.rel _ _ ⟨hA x hx, (harc _).2 (hA x hx), .inl rfl⟩)
          (.rel _ _ ⟨(harc _).2 (hA x hx), hAb, .inr (.inr rfl)⟩)
    | refl x => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => .symm _ _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => .trans _ _ _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  have reach : ∀ p, A p → ∃ x, H x ∧ Relation.EqvGen (P.IsPieceStep A) p (φ x) := by
    intro p hp
    by_cases hps : s p = c
    · obtain ⟨x, hx, e⟩ := (hφ p).1 ⟨hp, hps⟩
      exact ⟨x, hx, e ▸ .refl _⟩
    · obtain ⟨x, hx, e⟩ := (hφ (P.flipPoint p)).1
        ⟨(hflip p).2 hp, by rw [hs.flip]; revert hps; cases s p <;> cases c <;> simp⟩
      exact ⟨x, hx, e ▸ .rel _ _ ⟨hp, (hflip p).2 hp, .inr (.inl rfl)⟩⟩
  obtain ⟨x, hx, hpx⟩ := reach p hp
  obtain ⟨y, hy, hqy⟩ := reach q hq
  exact .trans _ _ _ hpx (.trans _ _ _ ((key x y (hjoin x y hx hy)).2 hx)
    (.symm _ _ hqy))

/-- A step round a vertex of the map crosses an edge of the curves and goes over the glued
side. -/
private theorem arc_step (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    {z : X} (hz : H z) (hbz : H (b z)) :
    P.arc (φ (a (b z))) = P.flipPoint (P.gluePoint (P.arc (φ z))) := by
  rw [hφa _ hbz, P.arc_arc, (hφb z hz hbz).2]

/-- Round a vertex inside, the points joined to the first one are those of its cycle. -/
private theorem exists_sameCycle_of_circleSetoid (hHa : ∀ x, H (a x) ↔ H x)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    {x : X} [Finite X] (hall : ∀ w, (a * b).SameCycle x w → H w) {q : Point P.count}
    (hq : circleSetoid P.flipPoint P.gluePoint (P.arc (φ x)) q) :
    ∃ w, (a * b).SameCycle x w ∧ (q = P.arc (φ w) ∨ q = P.flipPoint (P.arc (φ w))) := by
  classical
  let inC : Point P.count → Prop := fun q =>
    ∃ w, (a * b).SameCycle x w ∧ (q = P.arc (φ w) ∨ q = P.flipPoint (P.arc (φ w)))
  have hbH : ∀ w, (a * b).SameCycle x w → H (b w) := fun w hw =>
    (hHa _).1 (hall _ (Perm.sameCycle_apply_right.2 hw : (a * b).SameCycle x ((a * b) w)))
  have hf : ∀ q, inC q → inC (P.flipPoint q) := fun q ⟨w, hw, h⟩ =>
    ⟨w, hw, h.symm.imp (fun e => by rw [e, P.flipPoint_flipPoint]) fun e => by rw [e]⟩
  have hgl : ∀ q, inC q → inC (P.gluePoint q) := by
    rintro q ⟨w, hw, rfl | rfl⟩
    · refine ⟨_, Perm.sameCycle_apply_right.2 hw, .inr ?_⟩
      rw [Perm.mul_apply, arc_step hφa hφb (hall w hw) (hbH w hw), P.flipPoint_flipPoint]
    · have hw' : (a * b).SameCycle x ((a * b)⁻¹ w) :=
        (Perm.sameCycle_apply_right (f := a * b)).1 (by simpa using hw)
      refine ⟨_, hw', .inl ?_⟩
      have h := arc_step hφa hφb (hall _ hw') (hbH _ hw')
      rw [← Perm.mul_apply, show (a * b) ((a * b)⁻¹ w) = w from (a * b).apply_symm_apply w] at h
      rw [h, P.flipPoint_flipPoint, P.gluePoint_gluePoint]
  have key : ∀ y z, circleSetoid P.flipPoint P.gluePoint y z → (inC y ↔ inC z) := by
    intro y z h
    induction h with
    | rel y z h =>
      rcases h with rfl | rfl
      · exact ⟨hf y, fun h => P.flipPoint_flipPoint y ▸ hf _ h⟩
      · exact ⟨hgl y, fun h => P.gluePoint_gluePoint y ▸ hgl _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ q hq).1 ⟨x, .refl _ _, .inl rfl⟩

variable [Fintype X]

section Count

variable [Finite X] (hs : P.IsCoorientation s)
  (hφ : ∀ p, (A p ∧ s p = c) ↔ ∃ x, H x ∧ φ x = p)
  (hinj : ∀ x y, H x → H y → φ x = φ y → x = y)
include hs hφ hinj

omit [Fintype X] in
/-- The faces inside are the curves. -/
private theorem card_curves_eq (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
    (hHa : ∀ x, H (a x) ↔ H x)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x))) :
    Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
      (Subtype.val : {p // A p} → _))) =
      Nat.card {q : Quotient (Perm.SameCycle.setoid a) // ∀ x, Quotient.mk _ x = q → H x} := by
  classical
  have hA : ∀ x, H x → A (φ x) ∧ s (φ x) = c := fun x hx => (hφ _).2 ⟨x, hx, rfl⟩
  have hmem : ∀ q, A q → ∀ d, s q = d → (d = c → ∃ x, H x ∧ φ x = q) ∧
      (d ≠ c → ∃ x, H x ∧ φ x = P.flipPoint q) := fun q hq d hd =>
    ⟨fun h => (hφ q).1 ⟨hq, hd.trans h⟩, fun h => (hφ _).1 ⟨(hflip q).2 hq, by
      rw [hs.flip, hd]; cases d <;> cases c <;> simp_all⟩⟩
  have hclass : ∀ x z, a.SameCycle x z → H x →
      H z ∧ circleSetoid P.arc P.flipPoint (φ x) (φ z) := by
    intro x z h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact fun hx => ⟨hx, Setoid.refl' _ _⟩
    | succ n ih =>
      intro hx
      obtain ⟨hz, hxz⟩ := ih hx
      rw [pow_succ', Perm.mul_apply]
      refine ⟨(hHa _).2 hz, Setoid.trans' _ hxz ?_⟩
      rw [hφa _ hz]
      exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)
  have back : ∀ u v, circleSetoid P.arc P.flipPoint u v → ∀ x, H x →
      (φ x = u ∨ φ x = P.flipPoint u) →
        ∃ z, a.SameCycle x z ∧ (φ z = v ∨ φ z = P.flipPoint v) := by
    intro u v h
    suffices h' : (∀ x, H x → (φ x = u ∨ φ x = P.flipPoint u) →
        ∃ z, a.SameCycle x z ∧ (φ z = v ∨ φ z = P.flipPoint v)) ∧
      ∀ x, H x → (φ x = v ∨ φ x = P.flipPoint v) →
        ∃ z, a.SameCycle x z ∧ (φ z = u ∨ φ z = P.flipPoint u) from h'.1
    induction h with
    | rel u v h =>
      have step : ∀ w x, H x → (φ x = w ∨ φ x = P.flipPoint w) →
          ∃ z, a.SameCycle x z ∧ (φ z = P.arc w ∨ φ z = P.flipPoint (P.arc w)) := by
        intro w x hx hw
        rcases hw with hw | hw
        · refine ⟨a⁻¹ x, ⟨-1, by simp⟩, .inr ?_⟩
          have h' := hφa (a⁻¹ x) ((hHa _).1 (by simpa using hx))
          rw [show a (a⁻¹ x) = x by simp, hw] at h'
          rw [h', P.arc_arc, P.flipPoint_flipPoint]
        · refine ⟨a x, ⟨1, by simp⟩, .inl ?_⟩
          rw [hφa x hx, hw, P.flipPoint_flipPoint]
      rcases h with rfl | rfl
      · exact ⟨fun x hx hu => step u x hx hu,
          fun x hx hv => by simpa only [P.arc_arc] using step _ x hx hv⟩
      · exact ⟨fun x _ hu => ⟨x, .refl _ _, hu.symm.imp id fun e => by
            rw [e, P.flipPoint_flipPoint]⟩,
          fun x _ hv => ⟨x, .refl _ _, hv.symm.imp
            (fun e => by rw [e, P.flipPoint_flipPoint]) id⟩⟩
    | refl u => exact ⟨fun x _ h => ⟨x, .refl _ _, h⟩, fun x _ h => ⟨x, .refl _ _, h⟩⟩
    | symm u v _ ih => exact ⟨ih.2, ih.1⟩
    | trans u v w _ _ ih ih' =>
      refine ⟨fun x hx hu => ?_, fun x hx hw => ?_⟩
      · obtain ⟨z, hz, hv⟩ := ih.1 x hx hu
        obtain ⟨y, hy, hw⟩ := ih'.1 z (hclass x z hz hx).1 hv
        exact ⟨y, hz.trans hy, hw⟩
      · obtain ⟨z, hz, hv⟩ := ih'.2 x hx hw
        obtain ⟨y, hy, hu⟩ := ih.2 z (hclass x z hz hx).1 hv
        exact ⟨y, hz.trans hy, hu⟩
  symm
  refine Nat.card_eq_of_bijective (fun q => Quotient.mk _
    ⟨φ q.1.out, (hA _ (q.2 _ (Quotient.out_eq _))).1⟩) ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩ ⟨r, hr⟩ e
    simp only at e
    replace e : circleSetoid P.arc P.flipPoint (φ q.out) (φ r.out) := (Quotient.exact e :)
    have hxq := hq _ (Quotient.out_eq q)
    have hxr := hr _ (Quotient.out_eq r)
    obtain ⟨z, hz, hzr⟩ := back _ _ e q.out hxq (.inl rfl)
    have hzH := (hclass _ _ hz hxq).1
    have : φ z = φ r.out := hzr.resolve_right fun h => by
      have := congrArg s h
      simp [(hA z hzH).2, hs.flip, (hA _ hxr).2] at this
    refine Subtype.ext ?_
    show q = r
    rw [← Quotient.out_eq q, ← Quotient.out_eq r]
    exact Quotient.sound (hinj _ _ hzH hxr this ▸ hz)
  · intro q
    obtain ⟨⟨p, hp⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, hx, hxp⟩ : ∃ x, H x ∧ circleSetoid P.arc P.flipPoint (φ x) p := by
      by_cases hps : s p = c
      · obtain ⟨x, hx, e⟩ := (hmem p hp _ rfl).1 hps
        exact ⟨x, hx, e ▸ Setoid.refl' _ _⟩
      · obtain ⟨x, hx, e⟩ := (hmem p hp _ rfl).2 hps
        exact ⟨x, hx, e ▸ Setoid.symm' _ (circleSetoid_right _ _ p)⟩
    refine ⟨⟨Quotient.mk _ x, fun z hz => (hclass x z (Quotient.exact hz).symm hx).1⟩,
      Quotient.sound ((Setoid.trans' (circleSetoid P.arc P.flipPoint) (Setoid.symm' _ ?_) hxp :))⟩
    exact (hclass x _ (Perm.SameCycle.symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid a) x)))) hx).2

omit [Fintype X] in
/-- The edges inside are the sides inside the set. -/
private theorem card_innerSides_eq (hb : ∀ x, b (b x) = x) (harc : ∀ p, A (P.arc p) ↔ A p)
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    (hout : ∀ x, H x → ¬ H (b x) → C.kind (φ x).1 = .glued → ¬ A (P.gluePoint (φ x))) :
    Nat.card (Quotient ((circleSetoid P.arc P.gluePoint).comap
      (Subtype.val : {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} → _))) =
      Nat.card {q : Quotient (Perm.SameCycle.setoid b) // ∀ x, Quotient.mk _ x = q → H x} := by
  classical
  have hA : ∀ x, H x → A (φ x) ∧ s (φ x) = c := fun x hx => (hφ _).2 ⟨x, hx, rfl⟩
  have hcommute : ∀ p, P.arc (P.gluePoint p) = P.gluePoint (P.arc p) := P.arc_gluePoint
  have hin : ∀ q : {q : Quotient (Perm.SameCycle.setoid b) //
      ∀ x, Quotient.mk _ x = q → H x},
      H q.1.out ∧ H (b q.1.out) := fun q => ⟨q.2 _ (Quotient.out_eq _), q.2 _
    ((Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)).trans (Quotient.out_eq _))⟩
  have hgood : ∀ x, H x → H (b x) →
      A (φ x) ∧ C.kind (φ x).1 = .glued ∧ A (P.gluePoint (φ x)) := fun x hx hbx =>
    ⟨(hA x hx).1, (hφb x hx hbx).1, by
      have h := (hA _ hbx).1
      rwa [(hφb x hx hbx).2, ← hcommute, harc] at h⟩
  have four : ∀ u v, circleSetoid P.arc P.gluePoint u v →
      v = u ∨ v = P.arc u ∨ v = P.gluePoint u ∨ v = P.gluePoint (P.arc u) := by
    intro u v h
    let S : Point P.count → Prop := fun y =>
      y = u ∨ y = P.arc u ∨ y = P.gluePoint u ∨ y = P.gluePoint (P.arc u)
    have ha : ∀ y, S y → S (P.arc y) := by
      rintro y (rfl | rfl | rfl | rfl) <;> simp [S, hcommute, P.arc_arc]
    have hg : ∀ y, S y → S (P.gluePoint y) := by
      rintro y (rfl | rfl | rfl | rfl) <;> simp [S, P.gluePoint_gluePoint]
    have key : ∀ y z, circleSetoid P.arc P.gluePoint y z → (S y ↔ S z) := by
      intro y z hyz
      induction hyz with
      | rel y z hyz =>
        rcases hyz with rfl | rfl
        · exact ⟨ha y, fun h => P.arc_arc y ▸ ha _ h⟩
        · exact ⟨hg y, fun h => P.gluePoint_gluePoint y ▸ hg _ h⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key u v h).1 (.inl rfl)
  symm
  refine Nat.card_eq_of_bijective (fun q => Quotient.mk _
    ⟨φ q.1.out, hgood _ (hin q).1 (hin q).2⟩) ⟨?_, ?_⟩
  · rintro q r e
    simp only at e
    replace e : circleSetoid P.arc P.gluePoint (φ q.1.out) (φ r.1.out) := (Quotient.exact e :)
    obtain ⟨hx, hbx⟩ := hin q
    obtain ⟨hy, -⟩ := hin r
    refine Subtype.ext ?_
    rw [← Quotient.out_eq q.1, ← Quotient.out_eq r.1]
    have hsg : s (P.gluePoint (φ q.1.out)) = !c := by
      rw [hs.glue _ (hφb _ hx hbx).1, (hA _ hx).2]
    have hr := (hA _ hy).2
    rcases four _ _ e with h | h | h | h
    · rw [hinj _ _ hy hx h]
    · rw [h, hs.arc, (hA _ hx).2] at hr
      simp at hr
    · rw [h, hsg] at hr
      simp at hr
    · rw [← (hφb _ hx hbx).2] at h
      exact Quotient.sound (hinj _ _ hy hbx h ▸ ⟨1, by simp⟩)
  · intro q
    obtain ⟨⟨p, hp, hk, hg⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, hx, hxp, hkx, hgx⟩ : ∃ x, H x ∧ circleSetoid P.arc P.gluePoint (φ x) p ∧
        C.kind (φ x).1 = .glued ∧ A (P.gluePoint (φ x)) := by
      by_cases hps : s p = c
      · obtain ⟨x, hx, e⟩ := (hφ p).1 ⟨hp, hps⟩
        refine ⟨x, hx, ?_⟩
        rw [e]
        exact ⟨Setoid.refl' _ _, hk, hg⟩
      · obtain ⟨x, hx, e⟩ := (hφ (P.arc p)).1 ⟨(harc p).2 hp, by
          rw [hs.arc]; revert hps; cases s p <;> cases c <;> simp⟩
        refine ⟨x, hx, ?_⟩
        rw [e]
        exact ⟨Setoid.symm' _ (circleSetoid_left _ _ p), (P.kind_arc p).trans hk,
          by rwa [← hcommute, harc]⟩
    have hbx : H (b x) := by_contra fun h => hout x hx h hkx hgx
    refine ⟨⟨Quotient.mk _ x, fun z hz => ?_⟩,
      Quotient.sound ((Setoid.trans' (circleSetoid P.arc P.gluePoint) (Setoid.symm' _ ?_) hxp :))⟩
    · rcases (sameCycle_iff_of_involutive hb).1 (Quotient.exact hz).symm with rfl | rfl <;>
        assumption
    · show circleSetoid P.arc P.gluePoint (φ x)
        (φ (Quotient.mk (Perm.SameCycle.setoid b) x).out)
      rcases (sameCycle_iff_of_involutive hb).1 (Perm.SameCycle.symm
        (Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid b) x))))
        with e | e <;> rw [e]
      · rw [(hφb x hx hbx).2]
        exact Setoid.trans' _ (circleSetoid_left _ _ _) (circleSetoid_right _ _ _)

omit [Fintype X] [Finite X] hinj in
/-- Every point of the set is, across an edge of it, on a dart inside. -/
private theorem exists_dart_at (harc : ∀ p, A (P.arc p) ↔ A p)
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {p : Point P.count} (hp : A p) :
    ∃ x, H x ∧ circleSetoid P.flipPoint P.gluePoint p (P.arc (φ x)) := by
  by_cases hps : s p = c
  · obtain ⟨x, hx, e⟩ := (hφ (P.arc (P.flipPoint p))).1
      ⟨(harc _).2 ((hflip p).2 hp), by rw [hs.arc, hs.flip, hps, Bool.not_not]⟩
    refine ⟨x, hx, ?_⟩
    rw [e, P.arc_arc]
    exact circleSetoid_left _ _ p
  · obtain ⟨x, hx, e⟩ := (hφ (P.arc p)).1 ⟨(harc p).2 hp, by
      rw [hs.arc]; revert hps; cases s p <;> cases c <;> simp⟩
    refine ⟨x, hx, ?_⟩
    rw [e, P.arc_arc]

omit [Fintype X] in
/-- The vertices inside are the inner points. -/
private theorem card_innerPoints_eq (harc : ∀ p, A (P.arc p) ↔ A p)
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) (hHa : ∀ x, H (a x) ↔ H x)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    (hout : ∀ x, H x → ¬ H (b x) → C.kind (φ x).1 = .glued → ¬ A (P.gluePoint (φ x))) :
    Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
      (Subtype.val : {p // A p ∧ P.IsInner A p ∧
        ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued} → _))) =
      Nat.card {q : Quotient (Perm.SameCycle.setoid (a * b)) //
        ∀ x, Quotient.mk _ x = q → H x} := by
  classical
  have hA : ∀ x, H x → A (φ x) ∧ s (φ x) = c := fun x hx => (hφ _).2 ⟨x, hx, rfl⟩
  have hcommute : ∀ p, P.arc (P.gluePoint p) = P.gluePoint (P.arc p) := P.arc_gluePoint
  let ψ : X → Point P.count := fun x => P.arc (φ x)
  have hsψ : ∀ x, H x → s (ψ x) = !c := fun x hx => by rw [hs.arc, (hA x hx).2]
  have hnext : ∀ z, H z → H (b z) → ψ (a (b z)) = P.flipPoint (P.gluePoint (ψ z)) :=
    fun z hz hbz => arc_step hφa hφb hz hbz
  have hcyc : ∀ x, (∀ w, (a * b).SameCycle x w → H w) →
      ∀ q, circleSetoid P.flipPoint P.gluePoint (ψ x) q →
        ∃ w, (a * b).SameCycle x w ∧ (q = ψ w ∨ q = P.flipPoint (ψ w)) :=
    fun _ hall _ hq => exists_sameCycle_of_circleSetoid hHa hφa hφb hall hq
  have hgood : ∀ x, (∀ w, (a * b).SameCycle x w → H w) → A (ψ x) ∧ P.IsInner A (ψ x) ∧
      ∀ q, circleSetoid P.flipPoint P.gluePoint (ψ x) q → C.kind q.1 = .glued := by
    intro x hall
    have hw : ∀ w, (a * b).SameCycle x w → A (ψ w) ∧ C.kind (ψ w).1 = .glued := fun w hw =>
      have hbw : H (b w) :=
        (hHa _).1 (hall _ (Perm.sameCycle_apply_right.2 hw : (a * b).SameCycle x ((a * b) w)))
      ⟨(harc _).2 (hA w (hall w hw)).1,
        (P.kind_arc _).trans (hφb w (hall w hw) hbw).1⟩
    refine ⟨(hw x (.refl _ _)).1, fun q hq => ?_, fun q hq => ?_⟩ <;>
      obtain ⟨w, hxw, rfl | rfl⟩ := hcyc x hall q hq
    · exact (hw w hxw).1
    · exact (hflip _).2 (hw w hxw).1
    · exact (hw w hxw).2
    · -- its partner across the edge is glued to a point of the cycle
      have hw' : (a * b).SameCycle x ((a * b)⁻¹ w) :=
        (Perm.sameCycle_apply_right (f := a * b)).1 (by simpa using hxw)
      have h := hnext _ (hall _ hw') ((hHa _).1 (by
        rw [← Perm.mul_apply, show (a * b) ((a * b)⁻¹ w) = w from (a * b).apply_symm_apply w]
        exact hall w hxw))
      rw [← Perm.mul_apply, show (a * b) ((a * b)⁻¹ w) = w from (a * b).apply_symm_apply w] at h
      rw [h, P.flipPoint_flipPoint, fst_gluePoint, C.kind_glue]
      exact (hw _ hw').2
  have hin : ∀ (q : {q : Quotient (Perm.SameCycle.setoid (a * b)) //
      ∀ x, Quotient.mk _ x = q → H x}) (w), (a * b).SameCycle q.1.out w → H w := fun q w hw =>
    q.2 w ((Quotient.sound hw.symm).trans (Quotient.out_eq _))
  symm
  refine Nat.card_eq_of_bijective (fun q => Quotient.mk _
    ⟨ψ q.1.out, hgood _ (hin q)⟩) ⟨?_, ?_⟩
  · rintro q r e
    simp only at e
    replace e : circleSetoid P.flipPoint P.gluePoint (ψ q.1.out) (ψ r.1.out) :=
      (Quotient.exact e :)
    obtain ⟨w, hw, h⟩ := hcyc _ (hin q) _ e
    have hwH := hin q w hw
    have hr := r.2 _ (Quotient.out_eq _)
    rcases h with h | h
    · refine Subtype.ext ?_
      rw [← Quotient.out_eq q.1, ← Quotient.out_eq r.1]
      exact Quotient.sound (hinj _ _ hwH hr (P.arc.injective h.symm) ▸ hw)
    · have := congrArg s h
      rw [hsψ _ hr, hs.flip, hsψ _ hwH] at this
      simp at this
  · intro q
    obtain ⟨⟨p, hp, hinner, hglued⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, hx, hxp⟩ := exists_dart_at hs hφ harc hflip hp
    have hall : ∀ n : ℕ, H (((a * b) ^ n) x) ∧
        circleSetoid P.flipPoint P.gluePoint p (ψ (((a * b) ^ n) x)) := by
      intro n
      induction n with
      | zero => exact ⟨hx, hxp⟩
      | succ n ih =>
        obtain ⟨hz, hzp⟩ := ih
        set z := ((a * b) ^ n) x
        have hk : C.kind (φ z).1 = .glued := (P.kind_arc _).symm.trans (hglued _ hzp)
        have hg : A (P.gluePoint (φ z)) := by
          have h := hinner _ (Setoid.trans' _ hzp (circleSetoid_right _ _ (ψ z)))
          rwa [show P.gluePoint (ψ z) = P.arc (P.gluePoint (φ z)) from (hcommute _).symm,
            harc] at h
        have hbz : H (b z) := by_contra fun h => hout z hz h hk hg
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
        refine ⟨(hHa _).2 hbz, ?_⟩
        rw [hnext z hz hbz]
        exact Setoid.trans' _ hzp (Setoid.trans' _ (circleSetoid_right _ _ _)
          (circleSetoid_left _ _ _))
    have hall' : ∀ w, (a * b).SameCycle x w →
        H w ∧ circleSetoid P.flipPoint P.gluePoint p (ψ w) := fun w hw => by
      obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
      exact hall n
    refine ⟨⟨Quotient.mk _ x, fun z hz => (hall' z (Quotient.exact hz).symm).1⟩,
      Quotient.sound (Setoid.symm' _ ?_)⟩
    exact (hall' _ (Perm.SameCycle.symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid (a * b)) x))))).2

end Count

omit [Fintype X] in
/-- **The open Euler characteristic of a set of curves on one side of a sheet**: inner vertices,
less inner edges, plus faces, of a map that looks like the set there. -/
theorem openEuler_eq_card_faces [Finite X] (hb : ∀ x, b (b x) = x) (hs : P.IsCoorientation s)
    (harc : ∀ p, A (P.arc p) ↔ A p) (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
    (hHa : ∀ x, H (a x) ↔ H x) (hφ : ∀ p, (A p ∧ s p = c) ↔ ∃ x, H x ∧ φ x = p)
    (hinj : ∀ x y, H x → H y → φ x = φ y → x = y)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    (hout : ∀ x, H x → ¬ H (b x) → C.kind (φ x).1 = .glued → ¬ A (P.gluePoint (φ x))) :
    P.openEuler A =
      (Nat.card {q : Quotient (Perm.SameCycle.setoid (a * b)) //
          ∀ x, Quotient.mk _ x = q → H x} : ℤ) -
        Nat.card {q : Quotient (Perm.SameCycle.setoid b) // ∀ x, Quotient.mk _ x = q → H x} +
        Nat.card {q : Quotient (Perm.SameCycle.setoid a) // ∀ x, Quotient.mk _ x = q → H x} := by
  rw [openEuler, card_curves_eq hs hφ hinj hflip hHa hφa,
    card_innerSides_eq hs hφ hinj hb harc hφb hout,
    card_innerPoints_eq hs hφ hinj harc hflip hHa hφa hφb hout]

/-- **A disc of faces is an open disc of curves.** -/
theorem openEuler_of_faceDisc (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    (hs : P.IsCoorientation s) (harc : ∀ p, A (P.arc p) ↔ A p)
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) (hHa : ∀ x, H (a x) ↔ H x)
    (hjoin : ∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y) {x₀ y₀ : X} (hx₀ : H x₀)
    (hy₀ : ¬ H y₀) (hφ : ∀ p, (A p ∧ s p = c) ↔ ∃ x, H x ∧ φ x = p)
    (hinj : ∀ x y, H x → H y → φ x = φ y → x = y)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)))
    (hφb : ∀ x, H x → H (b x) → C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)))
    (hout : ∀ x, H x → ¬ H (b x) → C.kind (φ x).1 = .glued → ¬ A (P.gluePoint (φ x))) :
    P.openEuler A = 1 := by
  have key := card_inner_of_planar hb hne hconn hplanar hHa hjoin hx₀ hy₀
  rw [openEuler_eq_card_faces hb hs harc hflip hHa hφ hinj hφa hφb hout]
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

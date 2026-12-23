/-
The surface of the ends of a product part over its base.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.EndCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Strip

/-!
# Ends over the base

The ends linked to a side make up a connected surface of polygons, turned round by `componentTurn`
and glued by `componentPartner`. The mirror `opposite` carries it to the surface linked to the
other end. If the two are apart and the base is connected, each of them is the base, so the
vertices, sides and cells of the base bound those of the surface.

## Main definitions

* `PatternedComplex.EndLinked`: the vertical darts of one surface of the ends.
* `IsProductPart.componentTurn`, `IsProductPart.componentPartner`.

## Main results

* `IsProductPart.exists_pow_eq_boundaryNext`: round the boundary one turns round the vertices.
* `IsProductPart.card_le_of_baseEuler_nonpos`: the count of a surface over a base that is no disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- The vertical dart `v` is in the surface of the ends of `w`. -/
def EndLinked (vert : Finset (Fin C.size)) (w v : Fin C.size) : Prop :=
  Relation.EqvGen (fun x y => x ∈ vert ∧ (y = C.endNext x ∨ y = C.endPartner x)) w v

variable {C}

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v w : Fin C.size}

include h

/-- The partner is that of the mirrored side. -/
theorem endPartner_opposite (hv : v ∈ vert) :
    C.endPartner (C.opposite v) = C.opposite (C.endPartner v) := by
  by_cases hg : C.kind v = .glued
  · rw [endPartner, if_pos ((C.kind_opposite v).trans hg), endPartner, if_pos hg,
      h.glue_opposite hv hg]
  · rw [endPartner, if_neg (by rwa [C.kind_opposite v]), endPartner, if_neg hg]

/-- A side is its own partner exactly at the boundary. -/
theorem endPartner_eq_self_iff (hv : v ∈ vert) : C.endPartner v = v ↔ C.kind v = .lake := by
  refine ⟨fun e => h.kind_eq_lake hv fun hg => C.glue_not_sameCycle v hg ?_,
    fun hk => by simp [endPartner, hk]⟩
  rw [endPartner, if_pos hg] at e
  exact (show C.next.SameCycle (C.glue v) v from
    ⟨2, by rw [zpow_two, Perm.mul_apply]; exact e⟩).symm

/-- Linked darts are sides together. -/
theorem mem_iff_of_endLinked {a b : Fin C.size} (hab : C.EndLinked vert a b) :
    a ∈ vert ↔ b ∈ vert := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨hx, rfl | rfl⟩ := hxy
    · exact iff_of_true hx (h.endNext_mem hx)
    · exact iff_of_true hx (h.endPartner_mem hx)
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A side linked to one is one. -/
theorem mem_of_endLinked (hw : w ∈ vert) (hv : C.EndLinked vert w v) : v ∈ vert :=
  (h.mem_iff_of_endLinked hv).1 hw

omit h in
/-- Linking is reflexive. -/
theorem endLinked_self (w : Fin C.size) : C.EndLinked vert w w :=
  .refl w

omit h in
/-- The next side of a linked one is linked, and conversely. -/
theorem endLinked_endNext_iff (hv : v ∈ vert) :
    C.EndLinked vert w (C.endNext v) ↔ C.EndLinked vert w v :=
  ⟨fun e => e.trans _ _ _ ((Relation.EqvGen.rel _ _ ⟨hv, .inl rfl⟩).symm _ _),
    fun e => e.trans _ _ _ (.rel _ _ ⟨hv, .inl rfl⟩)⟩

omit h in
/-- The partner of a linked side is linked, and conversely. -/
theorem endLinked_endPartner_iff (hv : v ∈ vert) :
    C.EndLinked vert w (C.endPartner v) ↔ C.EndLinked vert w v :=
  ⟨fun e => e.trans _ _ _ ((Relation.EqvGen.rel _ _ ⟨hv, .inr rfl⟩).symm _ _),
    fun e => e.trans _ _ _ (.rel _ _ ⟨hv, .inr rfl⟩)⟩

/-- The mirror keeps linking. -/
theorem endLinked_opposite {a b : Fin C.size} (hab : C.EndLinked vert a b) :
    C.EndLinked vert (C.opposite a) (C.opposite b) := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨hx, rfl | rfl⟩ := hxy
    · rw [endNext_apply, h.opposite_opposite _ (h.flip_mem x hx)]
      exact (Relation.EqvGen.rel _ _ ⟨h.flip_mem x hx, .inl (endNext_flip x).symm⟩).symm _ _
    · exact .rel _ _ ⟨h.opposite_mem x hx, .inr (h.endPartner_opposite hx).symm⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm _ _
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- When the mirror moves the surface away, no side and its mirror are both in it. -/
theorem not_endLinked_opposite (hw : w ∈ vert) (hdis : ¬ C.EndLinked vert w (C.opposite w))
    (hv : C.EndLinked vert w v) : ¬ C.EndLinked vert w (C.opposite v) := fun e => by
  have h₁ := h.endLinked_opposite e
  rw [h.opposite_opposite v (h.mem_of_endLinked hw hv)] at h₁
  exact hdis (hv.trans _ _ _ (h₁.symm _ _))

/-- The other end's side over the head is linked exactly with the mirror. -/
theorem endLinked_flip_iff (hv : v ∈ vert) :
    C.EndLinked vert w (C.flip v) ↔ C.EndLinked vert w (C.opposite v) := by
  rw [← endLinked_endNext_iff (h.flip_mem v hv), endNext_flip]

/-- The side glued on is linked exactly with the mirror. -/
theorem endLinked_glue_iff (hv : v ∈ vert) :
    C.EndLinked vert w (C.glue v) ↔
      if C.kind v = .glued then C.EndLinked vert w (C.opposite v)
      else C.EndLinked vert w v := by
  split
  next hg =>
    rw [← endLinked_endPartner_iff (h.opposite_mem v hv), h.endPartner_opposite hv, endPartner,
      if_pos hg, h.opposite_opposite _ (h.glue_vert v hv)]
  next hg => rw [C.glue_eq_self hg]

/-- **Over a connected base each side or its mirror is linked.** -/
theorem endLinked_or_opposite (hc : C.IsBaseConnected vert) (hw : w ∈ vert) (hv : v ∈ vert) :
    C.EndLinked vert w v ∨ C.EndLinked vert w (C.opposite v) := by
  let P : Fin C.size → Prop :=
    fun z => z ∈ vert ∧ (C.EndLinked vert w z ∨ C.EndLinked vert w (C.opposite z))
  suffices key : ∀ x y, Relation.EqvGen (C.BaseStep vert) x y → (P x ↔ P y) from
    ((key w v (hc w hw v hv)).1 ⟨hw, .inl (endLinked_self w)⟩).2
  have hflip : ∀ x, P x → P (C.flip x) := fun x ⟨hx, e⟩ => by
    refine ⟨h.flip_mem x hx, e.symm.imp (h.endLinked_flip_iff hx).2 fun e => ?_⟩
    rwa [← endNext_apply, endLinked_endNext_iff hx]
  have hglue : ∀ x, P x → P (C.glue x) := fun x ⟨hx, e⟩ => by
    refine ⟨h.glue_vert x hx, ?_⟩
    by_cases hg : C.kind x = .glued
    · refine e.symm.imp (fun e => ?_) fun e => ?_
      · rwa [h.endLinked_glue_iff hx, if_pos hg]
      · rwa [← show C.endPartner x = C.opposite (C.glue x) from if_pos hg,
          endLinked_endPartner_iff hx]
    · rwa [C.glue_eq_self hg]
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, -, rfl | rfl | rfl⟩ := hxy
    · exact ⟨hflip x, fun e => C.flip_flip x ▸ hflip _ e⟩
    · rw [← opposite_apply]
      simp only [P, hx, h.opposite_mem x hx, true_and, h.opposite_opposite x hx]
      exact or_comm
    · exact ⟨hglue x, fun e => C.glue_glue x ▸ hglue _ e⟩
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The turn round the polygons of a surface of the ends. -/
def componentTurn (hw : w ∈ vert) : Perm {v // C.EndLinked vert w v} where
  toFun x := ⟨C.endNext x.1, (endLinked_endNext_iff (h.mem_of_endLinked hw x.2)).2 x.2⟩
  invFun x := ⟨C.flip (C.opposite x.1), by
    have hm := h.mem_of_endLinked hw x.2
    rw [h.endLinked_flip_iff (h.opposite_mem _ hm), h.opposite_opposite _ hm]
    exact x.2⟩
  left_inv x := Subtype.ext <| by
    simp only [endNext_apply, h.opposite_opposite _ (h.flip_mem _ (h.mem_of_endLinked hw x.2)),
      C.flip_flip]
  right_inv x := Subtype.ext <| by
    simp only [endNext_flip, h.opposite_opposite _ (h.mem_of_endLinked hw x.2)]

/-- The gluing of a surface of the ends. -/
def componentPartner (hw : w ∈ vert) : Perm {v // C.EndLinked vert w v} :=
  Function.Involutive.toPerm
    (fun x => ⟨C.endPartner x.1, (endLinked_endPartner_iff (h.mem_of_endLinked hw x.2)).2 x.2⟩)
    fun x => Subtype.ext (h.endPartner_endPartner (h.mem_of_endLinked hw x.2))

/-- The turn of a surface is `endNext`. -/
@[simp]
theorem coe_componentTurn (hw : w ∈ vert) (x : {v // C.EndLinked vert w v}) :
    (h.componentTurn hw x).1 = C.endNext x.1 := rfl

/-- The gluing of a surface is `endPartner`. -/
@[simp]
theorem coe_componentPartner (hw : w ∈ vert) (x : {v // C.EndLinked vert w v}) :
    (h.componentPartner hw x).1 = C.endPartner x.1 := rfl

/-- The gluing of a surface is an involution. -/
theorem componentPartner_componentPartner (hw : w ∈ vert) (x : {v // C.EndLinked vert w v}) :
    h.componentPartner hw (h.componentPartner hw x) = x :=
  Subtype.ext (h.endPartner_endPartner (h.mem_of_endLinked hw x.2))

/-- The fixed sides of the gluing of a surface are those at lakes. -/
theorem componentPartner_eq_self_iff (hw : w ∈ vert) (x : {v // C.EndLinked vert w v}) :
    h.componentPartner hw x = x ↔ C.kind x.1 = .lake := by
  rw [Subtype.ext_iff, coe_componentPartner,
    h.endPartner_eq_self_iff (h.mem_of_endLinked hw x.2)]

/-- The surface is connected. -/
theorem eqvGen_component (hw : w ∈ vert) (x : {v // C.EndLinked vert w v}) :
    Relation.EqvGen (fun a b => b = h.componentPartner hw a ∨
      b = (h.componentTurn hw * h.componentPartner hw) a) ⟨w, endLinked_self w⟩ x := by
  let R : {v // C.EndLinked vert w v} → {v // C.EndLinked vert w v} → Prop := fun a b =>
    b = h.componentPartner hw a ∨ b = (h.componentTurn hw * h.componentPartner hw) a
  suffices key : ∀ a b, C.EndLinked vert a b → ∀ (ha : C.EndLinked vert w a)
      (hb : C.EndLinked vert w b), Relation.EqvGen R ⟨a, ha⟩ ⟨b, hb⟩ from key w x.1 x.2 _ _
  intro a b hab
  induction hab with
  | rel a b hab =>
    intro ha hb
    rcases hab.2 with e | e
    · refine (Relation.EqvGen.rel (r := R) ⟨a, ha⟩ (h.componentPartner hw ⟨a, ha⟩) (.inl rfl)).trans
        _ _ _ (.rel _ _ (.inr ?_))
      rw [Perm.mul_apply, componentPartner_componentPartner]
      exact Subtype.ext e
    · exact .rel _ _ (.inl (Subtype.ext e))
  | refl a => exact fun _ _ => .refl _
  | symm a b _ ih => exact fun hb ha => (ih ha hb).symm _ _
  | trans a b c hab _ ih ih' =>
    exact fun ha hc => (ih ha (ha.trans _ _ _ hab)).trans _ _ _ (ih' (ha.trans _ _ _ hab) hc)

/-- **The next side round the boundary is reached by turning round one vertex.** -/
theorem exists_pow_eq_boundaryNext (hw : w ∈ vert) (x : {v // C.EndLinked vert w v})
    (hk : C.kind x.1 = .lake) :
    ∃ n, (((h.componentTurn hw * h.componentPartner hw) ^ n) x).1 = C.boundaryNext x.1 := by
  have hx := h.mem_of_endLinked hw x.2
  obtain ⟨n, hn, hmark⟩ := h.exists_fan hx hk
  let t := h.componentTurn hw * h.componentPartner hw
  have ht : (t x).1 = C.endNext x.1 := by
    simp [t, (h.componentPartner_eq_self_iff hw x).2 hk]
  suffices key : ∀ i ≤ n,
      (C.turn ^ i) (C.endRim (C.endNext x.1)) = C.endRim ((t ^ (i + 1)) x).1 from
    ⟨n + 1, C.endRim.injective ((key n le_rfl).symm.trans hn)⟩
  intro i
  induction i with
  | zero => intro _; rw [pow_zero, Perm.one_apply, pow_one, ht]
  | succ i ih =>
    intro hi
    set y := (t ^ (i + 1)) x with hy
    have hym := h.mem_of_endLinked hw y.2
    have hg : C.kind y.1 = .glued := by
      by_contra hg
      have := hmark i (by omega)
      rw [ih (by omega), h.mark_endRim hym, h.kind_eq_lake hym hg] at this
      cases this
    rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ' t, Perm.mul_apply, ← hy, turn_apply,
      h.boundaryMate_endRim_of_glued hym hg, h.next_endRim (h.endPartner_mem hym)]
    rfl

/-- The inner vertices and the boundary sides of a surface of the ends with one circle of
boundary are at most the vertices of the base. -/
theorem card_vertices_le_numCircles (hw : w ∈ vert) (hc : C.IsBaseConnected vert)
    (hdis : ¬ C.EndLinked vert w (C.opposite w))
    (hone : ∀ x, C.kind x.1 = .lake → (h.componentTurn hw * h.componentPartner hw).SameCycle
      ⟨w, endLinked_self w⟩ x) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (h.componentTurn hw * h.componentPartner hw)) //
          q ≠ ⟦⟨w, endLinked_self w⟩⟧} +
        Nat.card {x // h.componentPartner hw x = x} ≤
      numCircles h.toIsProductSet.endPerm h.toIsProductSet.gluePerm := by
  classical
  set hs := h.toIsProductSet
  set g := h.componentPartner hw
  set t := h.componentTurn hw * g with ht
  have hmem : ∀ x : {v // C.EndLinked vert w v}, x.1 ∈ vert := fun x => h.mem_of_endLinked hw x.2
  have hno : ∀ {v}, C.EndLinked vert w v → ¬ C.EndLinked vert w (C.opposite v) :=
    h.not_endLinked_opposite hw hdis
  have hflip : ∀ {v}, v ∈ vert → C.EndLinked vert w v → ¬ C.EndLinked vert w (C.flip v) :=
    fun hv e e' => hno e ((h.endLinked_flip_iff hv).1 e')
  have hgl : ∀ z : vert, ((hs.gluePerm z : vert) : Fin C.size) = C.glue z.1 := fun z =>
    congrArg Subtype.val (dif_pos (h.glue_vert _ z.2))
  have hor : ∀ z : vert, ¬ C.EndLinked vert w z.1 → C.EndLinked vert w (C.opposite z.1) :=
    fun z => (h.endLinked_or_opposite hc hw z.2).resolve_left
  let Ψ : vert → Quotient (Perm.SameCycle.setoid t) := fun z =>
    if hz : C.EndLinked vert w z.1 then ⟦g ⟨z.1, hz⟩⟧ else ⟦⟨C.opposite z.1, hor z hz⟩⟧
  have hΨflip : ∀ z : vert, C.EndLinked vert w z.1 → Ψ (hs.endPerm z) = Ψ z := by
    intro z hz
    simp only [Ψ, dif_pos hz]
    rw [dif_neg (show ¬ C.EndLinked vert w (hs.endPerm z).1 from hflip z.2 hz)]
    refine (Quotient.sound (⟨1, Subtype.ext ?_⟩ : t.SameCycle (g ⟨z.1, hz⟩) _)).symm
    rw [zpow_one, ht, Perm.mul_apply, h.componentPartner_componentPartner hw]
    rfl
  have hΨe : ∀ z : vert, Ψ z = Ψ (hs.endPerm z) := by
    intro z
    by_cases hz : C.EndLinked vert w z.1
    · exact (hΨflip z hz).symm
    · have := hΨflip (hs.endPerm z) ((h.endLinked_flip_iff z.2).2 (hor z hz))
      rwa [show hs.endPerm (hs.endPerm z) = z from Subtype.ext (C.flip_flip z.1)] at this
  have hΨglue : ∀ z : vert, C.EndLinked vert w z.1 → Ψ (hs.gluePerm z) = Ψ z := by
    intro z hz
    by_cases hk : C.kind z.1 = .glued
    · have hn : ¬ C.EndLinked vert w (hs.gluePerm z).1 := by
        rw [hgl, h.endLinked_glue_iff z.2, if_pos hk]
        exact hno hz
      simp only [Ψ, dif_pos hz, dif_neg hn]
      refine congrArg _ (Subtype.ext ?_)
      simp [g, hgl, endPartner, hk]
    · rw [show hs.gluePerm z = z from Subtype.ext (by rw [hgl, C.glue_eq_self hk])]
  have hΨg : ∀ z : vert, Ψ z = Ψ (hs.gluePerm z) := by
    intro z
    by_cases hz : C.EndLinked vert w z.1
    · exact (hΨglue z hz).symm
    by_cases hk : C.kind z.1 = .glued
    · have := hΨglue (hs.gluePerm z)
        (by rw [hgl, h.endLinked_glue_iff z.2, if_pos hk]; exact hor z hz)
      rwa [show hs.gluePerm (hs.gluePerm z) = z from
        Subtype.ext (by rw [hgl, hgl, C.glue_glue])] at this
    · rw [show hs.gluePerm z = z from Subtype.ext (by rw [hgl, C.glue_eq_self hk])]
  let Ψ' : Quotient (circleSetoid hs.endPerm hs.gluePerm) → Quotient (Perm.SameCycle.setoid t) :=
    Quotient.lift Ψ fun _ _ e => circleSetoid_le (r := Setoid.ker Ψ) hΨe hΨg e
  rw [← Nat.card_sum, numCircles]
  let f : {q : Quotient (Perm.SameCycle.setoid t) // q ≠ ⟦⟨w, endLinked_self w⟩⟧} ⊕
      {x // g x = x} → Quotient (circleSetoid hs.endPerm hs.gluePerm) :=
    Sum.elim (fun q => ⟦⟨C.opposite q.1.out.1, h.opposite_mem _ (hmem _)⟩⟧)
      fun x => ⟦⟨x.1.1, hmem _⟩⟧
  have hf₁ : ∀ q, Ψ' (f (.inl q)) = q.1 := fun q => by
    simp only [f, Sum.elim_inl, Ψ', Quotient.lift_mk, Ψ, dif_neg (hno q.1.out.2)]
    rw [show (⟨C.opposite (C.opposite q.1.out.1), _⟩ : {v // C.EndLinked vert w v}) = q.1.out
      from Subtype.ext (h.opposite_opposite _ (hmem _)), Quotient.out_eq]
  have hf₂ : ∀ x, Ψ' (f (.inr x)) = ⟦⟨w, endLinked_self w⟩⟧ := fun x => by
    simp only [f, Sum.elim_inr, Ψ', Quotient.lift_mk, Ψ, dif_pos x.1.2]
    rw [x.2]
    exact Quotient.sound (hone _ ((h.componentPartner_eq_self_iff hw _).1 x.2)).symm
  refine Nat.card_le_card_of_injective f ?_
  rintro (q | x) (q' | x') e
  · have := congrArg Ψ' e
    rw [hf₁, hf₁] at this
    exact congrArg _ (Subtype.ext this)
  · exact absurd ((hf₁ q).symm.trans ((congrArg Ψ' e).trans (hf₂ x'))) q.2
  · exact absurd ((hf₁ q').symm.trans ((congrArg Ψ' e).symm.trans (hf₂ x))) q'.2
  · have hk : ∀ y : {x // g x = x}, C.kind y.1.1 = .lake := fun y =>
      (h.componentPartner_eq_self_iff hw _).1 y.2
    simp only [f, Sum.elim_inr] at e
    have hcirc : circleSetoid C.flip C.glue x.1.1 x'.1.1 :=
      circleSetoid_le (α := ⇑hs.endPerm) (τ := ⇑hs.gluePerm)
        (r := Setoid.comap (fun z : vert => (z : Fin C.size)) (circleSetoid C.flip C.glue))
        (fun z => circleSetoid_apply_left C.flip C.glue z.1)
        (fun z => by
          change circleSetoid C.flip C.glue z.1 (hs.gluePerm z).1
          rw [hgl]
          exact circleSetoid_apply_right C.flip C.glue z.1)
        (Quotient.exact e)
    rcases eq_or_eq_boundaryMate (by simp [hk x]) (by simp [hk x']) hcirc with e' | e'
    · exact congrArg _ (Subtype.ext (Subtype.ext e'.symm))
    · obtain ⟨n, hn⟩ := h.exists_pow_eq_boundaryNext hw x.1 (hk x)
      refine absurd x'.1.2 ?_
      rw [e', ← h.opposite_boundaryNext (hmem _), ← hn]
      exact hno ((t ^ n) x.1).2

/-- The polygons of a surface of the ends are at most the cells of the base. -/
theorem card_polygons_le_numCircles (hw : w ∈ vert) (hc : C.IsBaseConnected vert)
    (hdis : ¬ C.EndLinked vert w (C.opposite w)) :
    Nat.card (Quotient (Perm.SameCycle.setoid (h.componentTurn hw))) ≤
      numCircles h.toIsProductSet.endPerm h.toIsProductSet.sidePerm := by
  classical
  set hs := h.toIsProductSet
  set σ := h.componentTurn hw
  have hmem : ∀ x : {v // C.EndLinked vert w v}, x.1 ∈ vert := fun x => h.mem_of_endLinked hw x.2
  have hno : ∀ {v}, C.EndLinked vert w v → ¬ C.EndLinked vert w (C.opposite v) :=
    h.not_endLinked_opposite hw hdis
  have hflip : ∀ {v}, v ∈ vert → C.EndLinked vert w v → ¬ C.EndLinked vert w (C.flip v) :=
    fun hv e e' => hno e ((h.endLinked_flip_iff hv).1 e')
  have hor : ∀ z : vert, ¬ C.EndLinked vert w z.1 → C.EndLinked vert w (C.opposite z.1) :=
    fun z => (h.endLinked_or_opposite hc hw z.2).resolve_left
  let Φ : vert → Quotient (Perm.SameCycle.setoid σ) := fun z =>
    if hz : C.EndLinked vert w z.1 then ⟦⟨z.1, hz⟩⟧ else ⟦⟨C.opposite z.1, hor z hz⟩⟧
  have hΦflip : ∀ z : vert, C.EndLinked vert w z.1 → Φ (hs.endPerm z) = Φ z := by
    intro z hz
    simp only [Φ, dif_pos hz]
    rw [dif_neg (show ¬ C.EndLinked vert w (hs.endPerm z).1 from hflip z.2 hz)]
    exact (Quotient.sound (⟨1, Subtype.ext rfl⟩ : σ.SameCycle ⟨z.1, hz⟩ _)).symm
  have hΦe : ∀ z : vert, Φ z = Φ (hs.endPerm z) := by
    intro z
    by_cases hz : C.EndLinked vert w z.1
    · exact (hΦflip z hz).symm
    · have := hΦflip (hs.endPerm z) ((h.endLinked_flip_iff z.2).2 (hor z hz))
      rwa [show hs.endPerm (hs.endPerm z) = z from Subtype.ext (C.flip_flip z.1)] at this
  have hΦs : ∀ z : vert, Φ z = Φ (hs.sidePerm z) := by
    intro z
    by_cases hz : C.EndLinked vert w z.1
    · simp only [Φ, dif_pos hz]
      rw [dif_neg (show ¬ C.EndLinked vert w (hs.sidePerm z).1 from hno hz)]
      exact congrArg _ (Subtype.ext (h.opposite_opposite _ z.2).symm)
    · simp only [Φ, dif_neg hz]
      rw [dif_pos (show C.EndLinked vert w (hs.sidePerm z).1 from hor z hz)]
      rfl
  refine Nat.card_le_card_of_surjective
    (Quotient.lift Φ fun _ _ e => circleSetoid_le (r := Setoid.ker Φ) hΦe hΦs e) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨⟦⟨x.1, hmem x⟩⟧, dif_pos x.2⟩

/-- The edges of the base are at most the edges of a surface of the ends. -/
theorem numCircles_le_card_edges (hw : w ∈ vert) (hc : C.IsBaseConnected vert) :
    numCircles h.toIsProductSet.sidePerm h.toIsProductSet.gluePerm ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (h.componentPartner hw))) := by
  classical
  set hs := h.toIsProductSet
  set g := h.componentPartner hw
  have hmem : ∀ x : {v // C.EndLinked vert w v}, x.1 ∈ vert := fun x => h.mem_of_endLinked hw x.2
  have hgl : ∀ z : vert, ((hs.gluePerm z : vert) : Fin C.size) = C.glue z.1 := fun z =>
    congrArg Subtype.val (dif_pos (h.glue_vert _ z.2))
  have hor : ∀ z : vert, ¬ C.EndLinked vert w z.1 → C.EndLinked vert w (C.opposite z.1) :=
    fun z => (h.endLinked_or_opposite hc hw z.2).resolve_left
  let Θ : {v // C.EndLinked vert w v} → Quotient (circleSetoid hs.sidePerm hs.gluePerm) :=
    fun x => ⟦⟨x.1, hmem x⟩⟧
  have hΘ : ∀ x, Θ (g x) = Θ x := by
    intro x
    by_cases hk : C.kind x.1 = .glued
    · refine Quotient.sound (Setoid.symm' _ ?_)
      have h₁ := circleSetoid_apply_right hs.sidePerm hs.gluePerm ⟨x.1, hmem x⟩
      refine Setoid.trans' _ h₁ ?_
      have h₂ := circleSetoid_apply_left hs.sidePerm hs.gluePerm (hs.gluePerm ⟨x.1, hmem x⟩)
      rwa [show hs.sidePerm (hs.gluePerm ⟨x.1, hmem x⟩) = ⟨(g x).1, hmem (g x)⟩ from
        Subtype.ext (by
          change C.opposite (hs.gluePerm ⟨x.1, hmem x⟩).1 = C.endPartner x.1
          rw [hgl, endPartner, if_pos hk])] at h₂
    · rw [(h.componentPartner_eq_self_iff hw x).2 (h.kind_eq_lake (hmem x) hk)]
  have hpow : ∀ (n : ℕ) x, Θ ((g ^ n) x) = Θ x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, hΘ, ih]
  refine Nat.card_le_card_of_surjective (Quotient.lift Θ fun a b e => ?_) fun q => ?_
  · obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq e
    exact (hpow n a).symm
  induction q using Quotient.inductionOn with
  | _ z =>
    by_cases hz : C.EndLinked vert w z.1
    · exact ⟨⟦⟨z.1, hz⟩⟧, rfl⟩
    · refine ⟨⟦⟨C.opposite z.1, hor z hz⟩⟧, ?_⟩
      exact Quotient.sound
        (Setoid.symm' _ (circleSetoid_apply_left hs.sidePerm hs.gluePerm z))

/-- **The count of a surface of the ends over a base that is no disc**, when the surface has one
circle of boundary: its inner vertices, boundary sides and polygons are at most its edges. -/
theorem card_le_of_baseEuler_nonpos (hw : w ∈ vert) (hc : C.IsBaseConnected vert)
    (hdis : ¬ C.EndLinked vert w (C.opposite w))
    (hone : ∀ x, C.kind x.1 = .lake → (h.componentTurn hw * h.componentPartner hw).SameCycle
      ⟨w, endLinked_self w⟩ x)
    (hχ : baseEuler h.toIsProductSet ≤ 0) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (h.componentTurn hw * h.componentPartner hw)) //
          q ≠ ⟦⟨w, endLinked_self w⟩⟧} +
        Nat.card {x // h.componentPartner hw x = x} +
        Nat.card (Quotient (Perm.SameCycle.setoid (h.componentTurn hw))) ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (h.componentPartner hw))) := by
  have hV := h.card_vertices_le_numCircles hw hc hdis hone
  have hF := h.card_polygons_le_numCircles hw hc hdis
  have hE := h.numCircles_le_card_edges hw hc
  simp only [baseEuler] at hχ
  omega

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex

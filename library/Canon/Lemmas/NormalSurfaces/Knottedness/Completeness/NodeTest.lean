/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet

/-!
# The test of one component of a product part

The base of a product part that is glued to itself is a surface with boundary given by its
verticals: the side changes the end, the flip the side at a point and the gluing the cell. A
connected base with a side in the boundary has Euler characteristic at most one. In a disc with
fewer than four marked verticals the sides that a predicate selects make one run when it changes
at marks only.

## Main results

* `PatternedComplex.IsProductSet.isBorderedSurface_base`: the base is a surface with boundary.
* `PatternedComplex.IsProductSet.baseEuler_le_one`: with a side in the boundary it is no sphere.
* `PatternedComplex.IsProductSet.isConnected_run`: such a disc has one run of each kind of side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

namespace IsProductSet

variable (h : C.IsProductSet V)

/-- The vertical at the other end, spelt out. -/
theorem coe_endPerm (v : V) : (h.endPerm v).1 = C.flip v := rfl

/-- The vertical at the other edge of the side, spelt out. -/
theorem coe_sidePerm (v : V) : (h.sidePerm v).1 = C.next (C.next v) := rfl

variable {h} (hglue : ∀ d ∈ V, C.glue d ∈ V)

include hglue in
/-- The gluing of a part glued to itself is that of the complex. -/
theorem coe_gluePerm (v : V) : (h.gluePerm v).1 = C.glue v := by
  change (if hd : C.glue v ∈ V then (⟨C.glue v, hd⟩ : V) else v).1 = _
  rw [dif_pos (hglue v v.2)]

include hglue in
/-- The verticals fixed by the gluing are those of sides in the boundary. -/
theorem gluePerm_eq_self_iff (v : V) : h.gluePerm v = v ↔ C.kind v ≠ .glued := by
  rw [Subtype.ext_iff, coe_gluePerm hglue, ← not_iff_not, not_not]
  exact C.glue_ne_iff v

include h hglue in
/-- The two verticals of a side are glued to those of one side. -/
theorem glue_next_next {d : Fin C.size} (hd : d ∈ V) :
    C.glue (C.next (C.next d)) = C.next (C.next (C.glue d)) := by
  by_cases hg : C.kind d = .glued
  · have h₁ : C.next (C.glue (C.next d)) = C.glue d := C.next_glue_next d hg
    have h₂ : C.next (C.glue (C.next (C.next d))) = C.glue (C.next d) :=
      C.next_glue_next (C.next d) ((C.kind_next d).trans hg)
    refine C.next.injective (C.next.injective ?_)
    rw [h₂, h₁, h.rim _ (hglue d hd)]
  · rw [C.glue_eq_self hg, C.glue_eq_self]
    rwa [next_apply, C.kind_next, next_apply, C.kind_next]

include hglue in
/-- **The base is a surface with boundary.** -/
theorem isBorderedSurface_base : IsBorderedSurface h.sidePerm h.endPerm h.gluePerm where
  invol₀ v := Subtype.ext (h.rim v v.2)
  invol₁ v := Subtype.ext (C.flip_flip v)
  invol₂ v := Subtype.ext (by rw [coe_gluePerm hglue, coe_gluePerm hglue, C.glue_glue])
  ne₀ v e := h.next_next_ne v v.2 (congrArg Subtype.val e)
  ne₁ v e := C.flip_ne v (congrArg Subtype.val e)
  comm v := Subtype.ext (by
    rw [coe_gluePerm hglue, coe_sidePerm, coe_sidePerm, coe_gluePerm hglue,
      glue_next_next (h := h) hglue v.2])
  ne₀₂ v e := by
    have e' := congrArg Subtype.val e
    rw [coe_sidePerm, coe_gluePerm hglue] at e'
    by_cases hg : C.kind v = .glued
    · exact C.glue_not_sameCycle v hg ⟨2, by rw [zpow_two, Perm.mul_apply]; exact e'⟩
    · rw [C.glue_eq_self hg] at e'
      exact h.next_next_ne v v.2 e'

/-- The Euler characteristic of the base is that of the surface. -/
theorem baseEuler_eq_eulerChar :
    baseEuler h = eulerChar h.sidePerm h.endPerm h.gluePerm := by
  rw [baseEuler, eulerChar, Contraction.numCircles_comm h.sidePerm h.endPerm]

include hglue in
/-- A connected base is a connected surface. -/
theorem isConnected_base (hc : C.IsBaseConnected V) :
    FlagSurface.IsConnected h.sidePerm h.endPerm h.gluePerm := by
  let r₀ := h.sidePerm
  let r₁ := h.endPerm
  let r₂ := h.gluePerm
  suffices key : ∀ x y, Relation.EqvGen (C.BaseStep V) x y →
      (x ∈ V ↔ y ∈ V) ∧ ∀ (hx : x ∈ V) (hy : y ∈ V), flagSetoid r₀ r₁ r₂ ⟨x, hx⟩ ⟨y, hy⟩ from
    fun u v => (key u v (hc u u.2 v v.2)).2 u.2 v.2
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hy, hxy⟩ := hxy
    refine ⟨iff_of_true hx hy, fun _ _ => ?_⟩
    rcases hxy with rfl | rfl | rfl
    · exact flagSetoid_apply₁ r₀ r₁ r₂ ⟨x, hx⟩
    · exact flagSetoid_apply₀ r₀ r₁ r₂ ⟨x, hx⟩
    · have := flagSetoid_apply₂ r₀ r₁ r₂ ⟨x, hx⟩
      rwa [show r₂ ⟨x, hx⟩ = ⟨C.glue x, hy⟩ from Subtype.ext (coe_gluePerm hglue _)] at this
  | refl x => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => Setoid.symm' _ (ih.2 hy hx)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hz =>
      Setoid.trans' _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩

include hglue in
/-- **A connected base with a side in the boundary has Euler characteristic at most one.** -/
theorem baseEuler_le_one (hc : C.IsBaseConnected V) (hb : ∃ d ∈ V, C.kind d ≠ .glued) :
    baseEuler h ≤ 1 := by
  obtain ⟨d, hd, hk⟩ := hb
  rw [baseEuler_eq_eulerChar]
  exact (isBorderedSurface_base hglue).eulerChar_le_one (isConnected_base hglue hc)
    ((gluePerm_eq_self_iff hglue ⟨d, hd⟩).2 hk)

/-- Two boundary sides are next to each other in their run: the two verticals of one side, or two
sides at one vertex of the base, both selected. -/
def RunLinked (h : C.IsProductSet V) (p : Fin C.size → Prop) (u v : V) : Prop :=
  Relation.EqvGen (fun a b : V => C.kind a ≠ .glued ∧ C.kind b ≠ .glued ∧ p a ∧ p b ∧
    (b = h.sidePerm a ∨ circleSetoid h.endPerm h.gluePerm a b)) u v

include hglue in
/-- A class of the pairing at the boundary vertices without an end is the whole boundary circle
of a disc. -/
private theorem circleSetoid_of_forall_ne (hc : C.IsBaseConnected V) (hχ : baseEuler h = 1)
    (b : Perm V) (hb : ∀ w, b w = w ∨ b w = chainEnd h.endPerm h.gluePerm
      (isBorderedSurface_base (h := h) hglue).invol₁ (isBorderedSurface_base (h := h) hglue).ne₁
      (isBorderedSurface_base (h := h) hglue).invol₂ w)
    {x : V} (hx : h.gluePerm x = x) (hne : ∀ y, circleSetoid h.sidePerm b x y → b y ≠ y) (z : V)
    (hz : h.gluePerm z = z) : circleSetoid h.sidePerm b x z := by
  have hB := isBorderedSurface_base (h := h) hglue
  have hcon := isConnected_base (h := h) hglue hc
  set τ := chainEnd h.endPerm h.gluePerm hB.invol₁ hB.ne₁ hB.invol₂ with hτdef
  have hτ : ∀ x : V, τ (τ x) = x := chainEnd_chainEnd hB.invol₁ hB.ne₁ hB.invol₂
  have hcirc := hB.boundarySetoid_of_eulerChar_eq_one hcon
    (baseEuler_eq_eulerChar.symm.trans hχ) hx hz
  have hstep : ∀ y y', boundarySetoid h.sidePerm h.endPerm h.gluePerm y y' →
      (circleSetoid h.sidePerm b x y ↔ circleSetoid h.sidePerm b x y') := by
    intro y y' hyy
    induction hyy with
    | rel y y' hyy =>
      obtain ⟨hy, hy', rfl | hyy⟩ := hyy
      · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ y),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ y))⟩
      rcases eq_or_eq_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ hy hy' hyy with rfl | rfl
      · exact Iff.rfl
      · have hgo : ∀ w, h.gluePerm w = w → circleSetoid h.sidePerm b x w →
            circleSetoid h.sidePerm b x (τ w) := fun w hw e => by
          have := Setoid.trans' _ e (circleSetoid_right h.sidePerm b w)
          rwa [(hb w).resolve_left (hne w e)] at this
        exact ⟨hgo y hy, fun e => hτ y ▸ hgo _ hy' e⟩
    | refl y => exact Iff.rfl
    | symm y y' _ ih => exact ih.symm
    | trans y y' y'' _ _ ih ih' => exact ih.trans ih'
  exact (hstep x z hcirc).1 (Setoid.refl' _ x)

open scoped Classical in
/-- Four different selected sides whose other ends are not selected give eight marked verticals. -/
private theorem eight_le_verticalMarks {τ : V → V} (hτ : Function.Involutive τ)
    {p : Fin C.size → Prop}
    (hchange : ∀ x : V, C.kind x ≠ .glued ∧ p x → ¬ p (τ x) →
      C.mark x = true ∧ C.kind x = .lake ∧ C.mark (τ x) = true ∧ C.kind (τ x).1 = .lake)
    {U W : V → Prop} {x₁ x₂ y₁ y₂ : V} (hx : x₁ ≠ x₂) (hapart : ∀ {x y}, U x → W y → x ≠ y)
    (hx₁ : (C.kind x₁ ≠ .glued ∧ p x₁) ∧ ¬ p (τ x₁))
    (hx₂ : (C.kind x₂ ≠ .glued ∧ p x₂) ∧ ¬ p (τ x₂)) (hy : y₁ ≠ y₂)
    (hy₁ : (C.kind y₁ ≠ .glued ∧ p y₁) ∧ ¬ p (τ y₁))
    (hy₂ : (C.kind y₂ ≠ .glued ∧ p y₂) ∧ ¬ p (τ y₂))
    (hu₁ : U x₁) (hu₂ : U x₂) (hv₁ : W y₁) (hv₂ : W y₂) : 8 ≤ C.verticalMarks V := by
  let X : Finset V := {x₁, x₂, y₁, y₂}
  have hX : X.card = 4 := Finset.card_eq_four.2 ⟨x₁, x₂, y₁, y₂, hx, hapart hu₁ hv₁,
    hapart hu₁ hv₂, hapart hu₂ hv₁, hapart hu₂ hv₂, hy, rfl⟩
  have hXend : ∀ x ∈ X, (C.kind x.1 ≠ .glued ∧ p x) ∧ ¬ p (τ x) := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl)
    exacts [hx₁, hx₂, hy₁, hy₂]
  have hsub : (X ∪ X.image τ).image Subtype.val ⊆
      {d ∈ V | C.kind d = .lake ∧ C.mark d = true} := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    refine Finset.mem_filter.2 ⟨x.2, ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · have := hchange x (hXend x hx).1 (hXend x hx).2
      exact ⟨this.2.1, this.1⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      have := hchange z (hXend z hz).1 (hXend z hz).2
      exact ⟨this.2.2.2, this.2.2.1⟩
  have hdisj : Disjoint X (X.image τ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx'
    exact (hXend z hz).2 (hXend _ hx).1.2
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hτ.injective, hX] at this
  exact this

open scoped Classical in
include hglue in
/-- **A disc with fewer than four marked verticals has one run** of each kind of side, when the
kind changes at marked verticals only. -/
theorem isConnected_run (hc : C.IsBaseConnected V) (hχ : baseEuler h = 1)
    (hm : C.verticalMarks V < 8) {p : Fin C.size → Prop}
    (hside : ∀ d ∈ V, C.kind d ≠ .glued → (p (C.next (C.next d)) ↔ p d))
    (hchange : ∀ u v : V, C.kind u ≠ .glued → C.kind v ≠ .glued →
      circleSetoid h.endPerm h.gluePerm u v → p u → ¬ p v →
      C.mark u = true ∧ C.kind u = .lake ∧ C.mark v = true ∧ C.kind v = .lake)
    {u v : V} (hu : C.kind u ≠ .glued) (hv : C.kind v ≠ .glued) (hpu : p u) (hpv : p v) :
    RunLinked h p u v := by
  have hB := isBorderedSurface_base (h := h) hglue
  set τ := chainEnd h.endPerm h.gluePerm hB.invol₁ hB.ne₁ hB.invol₂ with hτdef
  let S : V → Prop := fun x => C.kind x ≠ .glued ∧ p x
  have hfix : ∀ x : V, C.kind x ≠ .glued → h.gluePerm x = x := fun x hx =>
    (gluePerm_eq_self_iff hglue x).2 hx
  have hτ : ∀ x : V, τ (τ x) = x := chainEnd_chainEnd hB.invol₁ hB.ne₁ hB.invol₂
  have hτk : ∀ x : V, C.kind x ≠ .glued → C.kind (τ x).1 ≠ .glued := fun x hx =>
    (gluePerm_eq_self_iff hglue _).1 (apply_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ (hfix x hx))
  have hτc : ∀ x : V, C.kind x ≠ .glued → circleSetoid h.endPerm h.gluePerm x (τ x) :=
    fun x hx => circleSetoid_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ (hfix x hx)
  have hτne : ∀ x : V, C.kind x ≠ .glued → τ x ≠ x := fun x hx =>
    chainEnd_ne hB.invol₁ hB.ne₁ hB.invol₂ (hfix x hx)
  let f : V → V := fun x => if S x ∧ S (τ x) then τ x else x
  have hf : Function.Involutive f := fun x => by
    by_cases hx : S x ∧ S (τ x)
    · simp [f, hx, hτ]
    · simp [f, hx]
  let b : Perm V := hf.toPerm f
  have hS₀ : ∀ x, S (h.sidePerm x) ↔ S x := fun x => by
    have hk : C.kind (h.sidePerm x).1 = C.kind x := by
      rw [coe_sidePerm, next_apply, C.kind_next, next_apply, C.kind_next]
    refine ⟨fun e => ⟨hk ▸ e.1, ?_⟩, fun e => ⟨hk.symm ▸ e.1, (hside x x.2 e.1).2 e.2⟩⟩
    exact (hside x x.2 (hk ▸ e.1)).1 e.2
  have hSb : ∀ x, S (b x) ↔ S x := fun x => by
    by_cases hx : S x ∧ S (τ x)
    · simp [b, f, hx]
    · simp [b, f, hx]
  have hlink : ∀ x y, circleSetoid h.sidePerm b x y →
      (S x ↔ S y) ∧ (S x → RunLinked h p x y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact ⟨(hS₀ x).symm, fun hx => .rel _ _
          ⟨hx.1, ((hS₀ x).2 hx).1, hx.2, ((hS₀ x).2 hx).2, .inl rfl⟩⟩
      · refine ⟨(hSb x).symm, fun hx => ?_⟩
        by_cases hx' : S x ∧ S (τ x)
        · rw [show b x = τ x by simp [b, f, hx']]
          exact .rel _ _ ⟨hx.1, hx'.2.1, hx.2, hx'.2.2, .inr (hτc x hx.1)⟩
        · rw [show b x = x by simp [b, f, hx']]
          exact .refl _
    | refl x => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => .symm _ _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => .trans _ _ _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  have hwhole : ∀ x, S x → (∀ y, circleSetoid h.sidePerm b x y → b y ≠ y) →
      ∀ z : V, C.kind z ≠ .glued → circleSetoid h.sidePerm b x z := fun x hx hne z hz =>
    circleSetoid_of_forall_ne hglue hc hχ b (fun w => by
      by_cases hw : S w ∧ S (τ w)
      exacts [.inr (if_pos hw), .inl (if_neg hw)]) (hfix x hx.1) hne z (hfix z hz)
  by_contra hnot
  have hsep : ¬ circleSetoid h.sidePerm b u v := fun e => hnot ((hlink u v e).2 ⟨hu, hpu⟩)
  -- each of the two classes has two ends
  have hends : ∀ x y : V, S x → C.kind y ≠ .glued → ¬ circleSetoid h.sidePerm b x y → ∃ x₁ x₂,
      x₁ ≠ x₂ ∧ S x₁ ∧ ¬ p (τ x₁) ∧ S x₂ ∧ ¬ p (τ x₂) ∧
        circleSetoid h.sidePerm b x x₁ ∧ circleSetoid h.sidePerm b x x₂ := by
    intro x y hx hy hxy
    obtain ⟨x₁, h₁, hb₁⟩ : ∃ x₁, circleSetoid h.sidePerm b x x₁ ∧ b x₁ = x₁ := by
      by_contra hn
      exact hxy (hwhole x hx (fun w e e' => hn ⟨w, e, e'⟩) y hy)
    obtain ⟨x₂, ⟨hne, hb₂, h₂⟩, -⟩ := existsUnique_other_fixed (b := b) hB.invol₀ hB.ne₀ hf hb₁
    have hend : ∀ w, circleSetoid h.sidePerm b x w → b w = w → S w ∧ ¬ p (τ w) := by
      intro w e hw
      have hSw := (hlink x w e).1.1 hx
      refine ⟨hSw, fun hp => hτne w hSw.1 ?_⟩
      rwa [show b w = τ w by simp [b, f, hSw, S, hτk w hSw.1, hp]] at hw
    have h₂' := Setoid.trans' _ h₁ h₂
    exact ⟨x₁, x₂, hne.symm, (hend x₁ h₁ hb₁).1, (hend x₁ h₁ hb₁).2, (hend x₂ h₂' hb₂).1,
      (hend x₂ h₂' hb₂).2, h₁, h₂'⟩
  obtain ⟨x₁, x₂, hx, hx₁, hx₁', hx₂, hx₂', hux₁, hux₂⟩ := hends u v ⟨hu, hpu⟩ hv hsep
  obtain ⟨y₁, y₂, hy, hy₁, hy₁', hy₂, hy₂', hvy₁, hvy₂⟩ :=
    hends v u ⟨hv, hpv⟩ hu fun e => hsep (Setoid.symm' _ e)
  exact absurd (eight_le_verticalMarks hτ (U := circleSetoid h.sidePerm b u)
    (W := circleSetoid h.sidePerm b v)
    (fun x hxS hxp => hchange x (τ x) hxS.1 (hτk x hxS.1) (hτc x hxS.1) hxS.2 hxp) hx
    (fun e e' he => hsep (Setoid.trans' _ e (Setoid.symm' _ (he.symm ▸ e'))))
    ⟨hx₁, hx₁'⟩ ⟨hx₂, hx₂'⟩ hy ⟨hy₁, hy₁'⟩ ⟨hy₂, hy₂'⟩ hux₁ hux₂ hvy₁ hvy₂) (by omega)

end IsProductSet

end NormalSurfaces.Knottedness.PatternedComplex

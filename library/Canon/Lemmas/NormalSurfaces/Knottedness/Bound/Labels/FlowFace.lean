/-
Signed faces of flows on surfaces with boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FlowPoint

/-!
# Signed faces of flows

Weigh a face of the surface cut at the support of a flow by four times its Euler characteristic
less the ends of its arcs in the lakes and less twice the changes of sign along it. Round every
point the corners of the faces weigh at least as much as the point, because of the least and the
greatest level there, so the faces weigh at least as much as the surface. A face of positive weight
is a disc of one sign with at most one arc in the lakes, and of two such faces one holds at most
half of the marks.

## Main results

* `NormalSurfaces.Knottedness.IsFlowOn.exists_isSignedFace`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*}

/-! ### The count over the faces -/

section Faces

variable (r₀ r₁ r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (c : Φ → ℤ)

/-- The number of classes with a property in one face. -/
private noncomputable def inFace (φ₀ : Φ) {t : Setoid Φ} (P : Quotient t → Prop) : ℕ :=
  Nat.card {v : Quotient t //
    P v ∧ ∃ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x ∧ Quotient.mk t x = v}

/-- Four times the Euler characteristic of a face, less the ends of its arcs in the lakes and
twice the changes of sign along it. -/
private noncomputable def weight (φ₀ : Φ) : ℤ :=
  4 * FlagSurface.eulerChar (FlagMove.componentPerm₀ r₀ r₁ (cutPerm r₂ h₂ c) φ₀)
      (FlagMove.componentPerm₁ r₀ r₁ (cutPerm r₂ h₂ c) φ₀)
      (FlagMove.componentPerm₂ r₀ r₁ (cutPerm r₂ h₂ c) φ₀) -
    inFace r₀ r₁ r₂ h₂ c φ₀ (IsLakeEnd r₁ r₂ (cutPerm r₂ h₂ c) c) -
    2 * inFace r₀ r₁ r₂ h₂ c φ₀ (IsMixed r₁ (cutPerm r₂ h₂ c) c)

variable {r₀ r₁ r₂ h₂ c} {L : Φ → ℤ} [Fintype Φ]

open Classical in
/-- The classes with a property in all faces are all of them. -/
private theorem sum_inFace {t : Setoid Φ}
    (ht : t ≤ flagSetoid r₀ r₁ (cutPerm r₂ h₂ c)) (P : Quotient t → Prop) :
    ∑ q : Quotient (flagSetoid r₀ r₁ (cutPerm r₂ h₂ c)), inFace r₀ r₁ r₂ h₂ c q.out P =
      (Finset.univ.filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v => Quotient.map' id (fun _ _ e => ht e) v)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inFace, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun v _ => and_congr_right fun _ => ?_)
  obtain ⟨y, rfl⟩ := Quotient.exists_rep v
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ((Quotient.sound (ht (Quotient.exact hxy))).symm.trans
      (Quotient.sound (Setoid.symm' _ hx))).trans (Quotient.out_eq q)
  · intro hy
    exact ⟨y, Quotient.exact ((Quotient.out_eq q).trans hy.symm), rfl⟩

open Classical in
/-- **The faces weigh at least as much as the surface.** -/
private theorem le_sum_weight (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂) :
    4 * FlagSurface.eulerChar r₀ r₁ r₂ - Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = v ∧ r₂ y = y ∧ c y ≠ 0} ≤
      ∑ q : Quotient (flagSetoid r₀ r₁ (cutPerm r₂ h.invol₂ c)),
        weight r₀ r₁ r₂ h.invol₂ c q.out := by
  have hb := hf.isBorderedSurface_cut h
  set r := cutPerm r₂ h.invol₂ c
  have hle₀₁ := circleSetoid_le (flagSetoid_apply₀ r₀ r₁ r) (flagSetoid_apply₁ r₀ r₁ r)
  have hle₀₂ := circleSetoid_le (flagSetoid_apply₀ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)
  have hle₁₂ := circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)
  have hall : ∀ {t : Setoid Φ}, t ≤ flagSetoid r₀ r₁ r →
      ∑ q : Quotient (flagSetoid r₀ r₁ r),
        Nat.card {v : Quotient t // ∃ x, flagSetoid r₀ r₁ r q.out x ∧ Quotient.mk t x = v} =
      Nat.card (Quotient t) := fun {t} ht => by
    simpa [inFace] using sum_inFace (h₂ := h.invol₂) ht fun _ => True
  have hweight : ∑ q : Quotient (flagSetoid r₀ r₁ r), weight r₀ r₁ r₂ h.invol₂ c q.out =
      4 * ((numCircles r₁ r : ℤ) - numCircles r₀ r + numCircles r₀ r₁) -
        (Finset.univ.filter (IsLakeEnd r₁ r₂ r c)).card -
        2 * (Finset.univ.filter (IsMixed r₁ r c)).card := by
    simp only [weight, FlagSurface.eulerChar, FlagMove.componentPerm₀, FlagMove.componentPerm₁,
      FlagMove.componentPerm₂, numCircles_component, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    rw [sum_inFace hle₁₂, sum_inFace hle₁₂, hall hle₁₂, hall hle₀₂, hall hle₀₁]
    rfl
  let down : Quotient (circleSetoid r₁ r) → Quotient (circleSetoid r₁ r₂) :=
    Quotient.map' id fun _ _ e => IsFlowOn.circleSetoid_cut_le h.invol₂ e
  have hpts : 4 * (numCircles r₁ r₂ : ℤ) - Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = v ∧ r₂ y = y ∧ c y ≠ 0} ≤
      ∑ u, cornerScore r₁ r₂ h.invol₂ c u := by
    rw [← Finset.sum_fiberwise Finset.univ down]
    refine le_trans ?_ (Finset.sum_le_sum fun v _ => four_le_sum_score hf h v)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, Finset.sum_boole, mul_comm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp [numCircles]
  have hscore : ∑ u, cornerScore r₁ r₂ h.invol₂ c u =
      4 * (numCircles r₁ r : ℤ) - (Finset.univ.filter (IsLakeEnd r₁ r₂ r c)).card -
        2 * (Finset.univ.filter (IsMixed r₁ r c)).card -
        (Finset.univ.filter fun x => r₂ x ≠ x ∧ c x ≠ 0).card := by
    simp only [cornerScore, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun x => r₂ x ≠ x ∧ c x ≠ 0)
      (f := fun x => Quotient.mk (circleSetoid r₁ r) x) (t := Finset.univ) fun _ _ =>
        Finset.mem_univ _]
    push_cast
    rw [numCircles, mul_comm]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.filter_filter]
    simp only [and_comm]
    congr 2
  have hsides : 4 * (numCircles r₀ r : ℤ) = 4 * numCircles r₀ r₂ +
      (Finset.univ.filter fun x => r₂ x ≠ x ∧ c x ≠ 0).card := by
    have h1 := h.four_mul_numCircles_sides
    have h2 := hb.four_mul_numCircles_sides
    rw [Nat.card_eq_fintype_card (α := {x // _}), Fintype.card_subtype] at h1 h2
    have h3 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x => r x = x) fun x => r₂ x = x
    rw [Finset.filter_filter, Finset.filter_filter] at h3
    have e1 : (Finset.univ.filter fun x => r x = x ∧ r₂ x = x) =
        Finset.univ.filter fun x => r₂ x = x := Finset.filter_congr fun x _ =>
      ⟨And.right, fun e => ⟨(hf.cutPerm_eq_self_iff _ x).2 (Or.inl e), e⟩⟩
    have e2 : (Finset.univ.filter fun x => r x = x ∧ ¬r₂ x = x) =
        Finset.univ.filter fun x => r₂ x ≠ x ∧ c x ≠ 0 := Finset.filter_congr fun x _ =>
      ⟨fun e => ⟨e.2, ((hf.cutPerm_eq_self_iff _ x).1 e.1).resolve_left e.2⟩,
        fun e => ⟨(hf.cutPerm_eq_self_iff _ x).2 (Or.inr e.2), e.1⟩⟩
    rw [e1, e2] at h3
    omega
  rw [hweight]
  unfold FlagSurface.eulerChar
  linarith

omit [Fintype Φ] in
/-- Every face has a side with a value. -/
private theorem exists_value_in_face (hf : IsFlowOn r₀ r₁ r₂ c L)
    (h : IsBorderedSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂) (hne : ∃ x, c x ≠ 0) (φ₀ : Φ) :
    ∃ z, flagSetoid r₀ r₁ (cutPerm r₂ h.invol₂ c) φ₀ z ∧ c z ≠ 0 := by
  by_contra! hno
  obtain ⟨x, hx⟩ := hne
  set r := cutPerm r₂ h.invol₂ c with hr
  have hclosed : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker fun y => flagSetoid r₀ r₁ r φ₀ y := by
    refine flagSetoid_le (fun y => propext ?_) (fun y => propext ?_) fun y => propext ?_
    · exact (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r) φ₀ y).symm
    · exact (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r) φ₀ y).symm
    · constructor
      · intro hy
        by_cases hfy : r₂ y = y
        · rwa [hfy]
        · have := Setoid.trans' _ hy (flagSetoid_apply₂ r₀ r₁ r y)
          rwa [hr, cutPerm_apply, hf.apply₂ h.invol₂ hfy, hno y hy, neg_zero,
            if_pos ⟨rfl, rfl⟩] at this
      · intro hy
        by_cases hfy : r₂ y = y
        · rwa [hfy] at hy
        · have := Setoid.trans' _ hy (flagSetoid_apply₂ r₀ r₁ r (r₂ y))
          have hzero := hno _ hy
          rw [hf.apply₂ h.invol₂ hfy, neg_eq_zero] at hzero
          rwa [hr, cutPerm_apply, h.invol₂, hzero, hno _ hy, if_pos ⟨rfl, rfl⟩] at this
  exact hx (hno x ((iff_of_eq (hclosed (hc φ₀ x))).1 (Setoid.refl' _ _)))

open Classical in
/-- **A face of positive weight is a signed face**, when it holds at most one mark; with an arc in
the lakes its weight is at most two. -/
private theorem isSignedFace_of_weight_pos (hf : IsFlowOn r₀ r₁ r₂ c L)
    (h : IsBorderedSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂) (hne : ∃ x, c x ≠ 0)
    (m : Φ → Prop) {φ₀ : Φ} (hpos : 0 < weight r₀ r₁ r₂ h.invol₂ c φ₀) :
    (inFace r₀ r₁ r₂ h.invol₂ c φ₀ (IsLakeMark r₁ r₂ (cutPerm r₂ h.invol₂ c) c m) ≤ 1 →
      IsSignedFace r₀ r₁ r₂ h.invol₂ c m φ₀) ∧
      (inFace r₀ r₁ r₂ h.invol₂ c φ₀ (IsLakeMark r₁ r₂ (cutPerm r₂ h.invol₂ c) c m) = 0 ∨
        weight r₀ r₁ r₂ h.invol₂ c φ₀ ≤ 2) := by
  have hb := hf.isBorderedSurface_cut h
  obtain ⟨z, hz, hcz⟩ := exists_value_in_face hf h hc hne φ₀
  set r := cutPerm r₂ h.invol₂ c with hr
  set e := inFace r₀ r₁ r₂ h.invol₂ c φ₀ (IsLakeEnd r₁ r₂ r c) with he
  set s := inFace r₀ r₁ r₂ h.invol₂ c φ₀ (IsMixed r₁ r c) with hs
  have hfix : ∀ x, c x ≠ 0 → r x = x := fun x hx =>
    (hf.cutPerm_eq_self_iff _ x).2 (Or.inr hx)
  have hle := (hb.component φ₀).eulerChar_le_one (FlagMove.isConnected_component _ _ _ _)
    (φ₀ := ⟨z, hz⟩) (Subtype.ext (hfix z hcz))
  rw [weight, ← hr, ← he, ← hs] at hpos ⊢
  have hone := le_antisymm hle (by omega)
  -- the changes of a property round the face
  let change : (Φ → Prop) → ℕ := fun A => Nat.card {v : Quotient (circleSetoid r₁ r) //
    ∃ x y, Quotient.mk _ x = v ∧ Quotient.mk _ y = v ∧ r x = x ∧ r y = y ∧
      (flagSetoid r₀ r₁ r φ₀ x ∧ A x) ∧ ¬(flagSetoid r₀ r₁ r φ₀ y ∧ A y)}
  have heven : ∀ A : Φ → Prop, (∀ x, r x = x → A x → A (r₀ x)) → Even (change A) := fun A hA =>
    hb.even_card_changes fun x hx e =>
      ⟨Setoid.trans' _ e.1 (flagSetoid_apply₀ r₀ r₁ r x), hA x hx e.2⟩
  have hround : ∀ A : Φ → Prop, (∀ x, r x = x → A x → A (r₀ x)) → change A = 0 →
      ∀ x y, flagSetoid r₀ r₁ r φ₀ x → flagSetoid r₀ r₁ r φ₀ y → r x = x → r y = y →
        A x → A y := fun A hA h0 x y hx hy hfx hfy hax =>
    (hb.forall_of_no_change (A := fun z => flagSetoid r₀ r₁ r φ₀ z ∧ A z)
      (fun u hu e => ⟨Setoid.trans' _ e.1 (flagSetoid_apply₀ r₀ r₁ r u), hA u hu e.2⟩) hone
      (fun u w hu hfu hfw huw hau => by
        by_contra hw
        exact absurd h0 (Nat.card_pos_iff.2 ⟨⟨⟨Quotient.mk _ u, u, w, rfl,
          Quotient.sound (Setoid.symm' _ huw), hfu, hfw, hau, hw⟩⟩, inferInstance⟩).ne')
      hx hy hfx hfy ⟨hx, hax⟩).2
  have hvK : ∀ {x y}, circleSetoid r₁ r x y → flagSetoid r₀ r₁ r φ₀ x →
      flagSetoid r₀ r₁ r φ₀ y := fun e hx =>
    Setoid.trans' _ hx (circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r) e)
  have hlake : change (fun x => c x = 0) = e := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ⟨?_, ?_⟩)
    · rintro ⟨x, y, rfl, hy, hfx, -, ⟨hx, hax⟩, hay⟩
      refine ⟨⟨⟨x, rfl, ((hf.cutPerm_eq_self_iff _ x).1 hfx).resolve_right (not_not.2 hax),
        hax⟩, y, hy, fun h0 => hay ⟨hvK (Quotient.exact hy.symm) hx, h0⟩⟩, x, hx, rfl⟩
    · rintro ⟨⟨⟨x, hxv, hfx, hax⟩, y, hyv, hcy⟩, w, hw, hwv⟩
      exact ⟨x, y, hxv, hyv, (hf.cutPerm_eq_self_iff _ x).2 (Or.inl hfx), hfix y hcy,
        ⟨hvK (Quotient.exact (hwv.trans hxv.symm)) hw, hax⟩, fun e => hcy e.2⟩
  have hsigned : change (fun x => 0 < c x) + change (fun x => c x < 0) ≤ e + 2 * s := by
    simp only [change, he, hs, inFace, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_add_card_inter, two_mul, ← add_assoc]
    refine Nat.add_le_add ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
      (Finset.card_le_card ?_) <;> intro v hv <;>
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
    · rcases hv with ⟨x, y, hxv, hyv, hfx, hfy, ⟨hxK, hx⟩, hy⟩ |
          ⟨x, y, hxv, hyv, hfx, hfy, ⟨hxK, hx⟩, hy⟩ <;>
        have hyK := hvK (Quotient.exact (hxv.trans hyv.symm)) hxK <;>
        simp only [hyK, true_and] at hy <;>
        by_cases h0 : c y = 0
      · exact Or.inl ⟨⟨⟨y, hyv, ((hf.cutPerm_eq_self_iff _ y).1 hfy).resolve_right
          (not_not.2 h0), h0⟩, x, hxv, by omega⟩, x, hxK, hxv⟩
      · exact Or.inr ⟨⟨⟨x, hxv, hx⟩, y, hyv, by omega⟩, x, hxK, hxv⟩
      · exact Or.inl ⟨⟨⟨y, hyv, ((hf.cutPerm_eq_self_iff _ y).1 hfy).resolve_right
          (not_not.2 h0), h0⟩, x, hxv, by omega⟩, x, hxK, hxv⟩
      · exact Or.inr ⟨⟨⟨y, hyv, by omega⟩, x, hxv, hx⟩, x, hxK, hxv⟩
    · obtain ⟨⟨x, -, hxv, -, -, -, ⟨hxK, hx⟩, -⟩, x', -, hxv', -, -, -, ⟨-, hx'⟩, -⟩ := hv
      exact ⟨⟨⟨x, hxv, hx⟩, x', hxv', hx'⟩, x, hxK, hxv⟩
  have hA₀ : ∀ x, r x = x → c x = 0 → c (r₀ x) = 0 := fun x _ e => (hf.apply₀ x).trans e
  have hAp : ∀ x, r x = x → 0 < c x → 0 < c (r₀ x) := fun x _ e => (hf.apply₀ x).symm ▸ e
  have hAn : ∀ x, r x = x → c x < 0 → c (r₀ x) < 0 := fun x _ e => (hf.apply₀ x).symm ▸ e
  obtain ⟨k, hk⟩ : Even e := hlake ▸ heven _ hA₀
  obtain ⟨kp, hkp⟩ := heven _ hAp
  obtain ⟨kn, hkn⟩ := heven _ hAn
  have hsign : (∀ x, flagSetoid r₀ r₁ r φ₀ x → 0 ≤ c x) ∨
      ∀ x, flagSetoid r₀ r₁ r φ₀ x → c x ≤ 0 := by
    by_contra! hmix
    obtain ⟨⟨x, hx, hcx⟩, y, hy, hcy⟩ := hmix
    have hp : change (fun z => 0 < c z) ≠ 0 := fun h0 => by
      have := hround _ hAp h0 y x hy hx (hfix y hcy.ne') (hfix x hcx.ne) hcy
      omega
    have hn : change (fun z => c z < 0) ≠ 0 := fun h0 => by
      have := hround _ hAn h0 x y hx hy (hfix x hcx.ne) (hfix y hcy.ne') hcx
      omega
    omega
  refine ⟨fun hmark => ⟨⟨z, hz, hcz⟩, hsign, hone, (show e ≤ 2 by omega), hmark⟩, ?_⟩
  rcases Nat.eq_zero_or_pos e with h0 | hpos'
  · refine Or.inl (Nat.card_eq_zero.2 (Or.inl ⟨?_⟩))
    rintro ⟨v, ⟨⟨x, hxv, hfx, h0x, -⟩, -⟩, y, hy, hyv⟩
    exact hcz (hround _ hA₀ (hlake.trans h0) x z (hvK (Quotient.exact (hyv.trans hxv.symm)) hy) hz
      ((hf.cutPerm_eq_self_iff _ x).2 (Or.inl hfx)) (hfix z hcz) h0x)
  · exact Or.inr (by omega)

open Classical in
/-- The marks inside the arcs of the faces are marks of the surface. -/
private theorem sum_marks_le (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    (m : Φ → Prop) :
    ∑ q : Quotient (flagSetoid r₀ r₁ (cutPerm r₂ h.invol₂ c)),
        inFace r₀ r₁ r₂ h.invol₂ c q.out (IsLakeMark r₁ r₂ (cutPerm r₂ h.invol₂ c) c m) ≤
      Nat.card {v : Quotient (circleSetoid r₁ r₂) //
        ∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0 ∧ m x} := by
  set r := cutPerm r₂ h.invol₂ c with hr
  rw [sum_inFace (circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card_of_injOn (Quotient.map' id fun _ _ e =>
    IsFlowOn.circleSetoid_cut_le h.invol₂ e) (fun v hv => ?_) fun v hv v' hv' he => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨⟨x, rfl, hx⟩, -⟩ := hv
    exact ⟨x, rfl, hx⟩
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨-, hzero⟩ := hv
    obtain ⟨x, rfl⟩ := Quotient.exists_rep v
    obtain ⟨x', rfl⟩ := Quotient.exists_rep v'
    suffices ∀ {u w}, circleSetoid r₁ r₂ u w →
        (circleSetoid r₁ r x u ↔ circleSetoid r₁ r x w) from
      Quotient.sound ((this (Quotient.exact he)).1 (Setoid.refl' _ _))
    intro u w huw
    induction huw with
    | rel u w e =>
      rcases e with rfl | rfl
      · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ u),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ u))⟩
      · by_cases hu : r₂ u = u
        · rw [hu]
        refine ⟨fun e => Setoid.trans' _ e ?_, fun e => Setoid.trans' _ e ?_⟩
        · have := circleSetoid_right r₁ r u
          rwa [hr, cutPerm_apply, hf.apply₂ h.invol₂ hu,
            hzero u (Quotient.sound (Setoid.symm' _ e)), neg_zero, if_pos ⟨rfl, rfl⟩] at this
        · have h0 : c (r₂ u) = 0 := hzero _ (Quotient.sound (Setoid.symm' _ e))
          have h1 : c u = 0 := by rwa [hf.apply₂ h.invol₂ hu, neg_eq_zero] at h0
          have := circleSetoid_right r₁ r (r₂ u)
          rwa [hr, cutPerm_apply, h.invol₂, h0, h1, if_pos ⟨rfl, rfl⟩] at this
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Faces

open Classical in
/-- **A flow has a signed face.** A flow that is not zero on a connected surface with boundary has
a face that is a disc of one sign with at most one arc in the lakes, holding at most one mark, if
four times the Euler characteristic exceeds the ends of such arcs and there is at most one mark,
or exceeds them by at least four and there are at most three. -/
theorem IsFlowOn.exists_isSignedFace [Finite Φ] {r₀ r₁ r₂ : Perm Φ} {c L : Φ → ℤ}
    (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    (hne : ∃ x, c x ≠ 0) {m : Φ → Prop} {e M : ℕ}
    (he : Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = v ∧ r₂ y = y ∧ c y ≠ 0} ≤ e)
    (hM : Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      ∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0 ∧ m x} ≤ M)
    (hcount : ((e : ℤ) < 4 * FlagSurface.eulerChar r₀ r₁ r₂ ∧ M ≤ 1) ∨
      ((e : ℤ) + 4 ≤ 4 * FlagSurface.eulerChar r₀ r₁ r₂ ∧ M ≤ 3)) :
    ∃ φ₀, IsSignedFace r₀ r₁ r₂ h.invol₂ c m φ₀ := by
  have := Fintype.ofFinite Φ
  let wt : Quotient (flagSetoid r₀ r₁ (cutPerm r₂ h.invol₂ c)) → ℤ := fun q =>
    weight r₀ r₁ r₂ h.invol₂ c q.out
  let mk' : Quotient (flagSetoid r₀ r₁ (cutPerm r₂ h.invol₂ c)) → ℕ := fun q =>
    inFace r₀ r₁ r₂ h.invol₂ c q.out (IsLakeMark r₁ r₂ (cutPerm r₂ h.invol₂ c) c m)
  suffices ∃ q, 0 < wt q ∧ mk' q ≤ 1 by
    obtain ⟨q, hq, hm1⟩ := this
    exact ⟨q.out, (isSignedFace_of_weight_pos hf h hc hne m hq).1 hm1⟩
  have hsum : 4 * FlagSurface.eulerChar r₀ r₁ r₂ - e ≤ ∑ q, wt q :=
    le_trans (by omega) (le_sum_weight hf h)
  have hmarks : ∑ q, mk' q ≤ M := (sum_marks_le hf h m).trans hM
  by_contra! hno
  rcases hcount with ⟨hpos, hM1⟩ | ⟨hfour, hM3⟩
  · have : ∑ q, wt q ≤ 0 := Finset.sum_nonpos fun q _ => not_lt.1 fun hq => by
      have := hno q hq
      have := Finset.single_le_sum (f := mk') (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
    omega
  · have hbound : ∑ q, wt q ≤ ∑ q with 0 < wt q, (2 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with hq
      · exact (isSignedFace_of_weight_pos hf h hc hne m hq).2.resolve_left fun e0 =>
          absurd (hno q hq) (by show ¬ 1 < mk' q; simp only [mk', e0]; omega)
      · omega
    rw [Finset.sum_const, nsmul_eq_mul] at hbound
    obtain ⟨q, hq, q', hq', hqq⟩ :=
      (Finset.one_lt_card (s := Finset.univ.filter fun q => 0 < wt q)).1 (by omega)
    have := hno q (Finset.mem_filter.1 hq).2
    have := hno q' (Finset.mem_filter.1 hq').2
    have := Finset.sum_le_sum_of_subset (f := mk') (Finset.subset_univ {q, q'})
    rw [Finset.sum_pair hqq] at this
    omega

end NormalSurfaces.Knottedness

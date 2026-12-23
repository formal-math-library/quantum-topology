/-
Surfaces cut at the support of a flow.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Surfaces cut at the support of a flow

A flow gives every side a value seen from each of its two polygons, negated from one to the other,
whose sum vanishes round every inner point, so that it is the change of a level of the corners.
Cutting along the sides where it is not zero leaves faces. A face that is a disc of one sign with
at most one arc in the lakes, and at most one mark inside that arc, is a signed face.

## Main definitions

* `NormalSurfaces.Knottedness.cutPerm`: changing the polygon off the support of a flow.
* `NormalSurfaces.Knottedness.IsFlowOn`, `NormalSurfaces.Knottedness.IsSignedFace`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*}

/-- Changing the polygon, except at the sides where a value is not zero. -/
def cutPerm (r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (c : Φ → ℤ) : Perm Φ :=
  let g : Φ → Φ := fun x => if c x = 0 ∧ c (r₂ x) = 0 then r₂ x else x
  have hg : Function.Involutive g := fun x => by
    by_cases h : c x = 0 ∧ c (r₂ x) = 0
    · simp [g, h, h₂]
    · simp [g, h]
  hg.toPerm g

/-- The change of the polygon off the support, on a flag. -/
theorem cutPerm_apply (r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (c : Φ → ℤ) (x : Φ) :
    cutPerm r₂ h₂ c x = if c x = 0 ∧ c (r₂ x) = 0 then r₂ x else x :=
  rfl

/-- Values at the flags, alike at both ends of a side, that are the changes of a level of the
corners across the inner sides and are not negative on the boundary. -/
structure IsFlowOn (r₀ r₁ r₂ : Perm Φ) (c L : Φ → ℤ) : Prop where
  /-- Both ends of a side have one value. -/
  apply₀ : ∀ φ, c (r₀ φ) = c φ
  /-- A corner has one level. -/
  corner : ∀ φ, L (r₁ φ) = L φ
  /-- Across an inner side the value is the change of the level. -/
  jump : ∀ φ, r₂ φ ≠ φ → c φ = L (r₂ φ) - L φ
  /-- Values on the boundary are not negative. -/
  nonneg : ∀ φ, r₂ φ = φ → 0 ≤ c φ

/-- A point with a side in the lakes and a side with a value: the end of an arc in the lakes. -/
def IsLakeEnd (r₁ r₂ r : Perm Φ) (c : Φ → ℤ) (v : Quotient (circleSetoid r₁ r)) : Prop :=
  (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧ ∃ y, Quotient.mk _ y = v ∧ c y ≠ 0

/-- A marked point inside an arc in the lakes. -/
def IsLakeMark (r₁ r₂ r : Perm Φ) (c : Φ → ℤ) (m : Φ → Prop)
    (v : Quotient (circleSetoid r₁ r)) : Prop :=
  (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0 ∧ m x) ∧ ∀ y, Quotient.mk _ y = v → c y = 0

/-- A face of the surface cut where the value is not zero: a disc of one sign with at most one arc
in the lakes, and at most one mark inside it. -/
structure IsSignedFace (r₀ r₁ r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (c : Φ → ℤ) (m : Φ → Prop)
    (φ₀ : Φ) : Prop where
  /-- The face has a side with a value. -/
  exists_ne : ∃ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x ∧ c x ≠ 0
  /-- Its values have one sign. -/
  sign : (∀ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x → 0 ≤ c x) ∨
    ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x → c x ≤ 0
  /-- It is a disc. -/
  eulerChar : FlagSurface.eulerChar (FlagMove.componentPerm₀ r₀ r₁ (cutPerm r₂ h₂ c) φ₀)
    (FlagMove.componentPerm₁ r₀ r₁ (cutPerm r₂ h₂ c) φ₀)
    (FlagMove.componentPerm₂ r₀ r₁ (cutPerm r₂ h₂ c) φ₀) = 1
  /-- It has at most one arc in the lakes. -/
  ends : Nat.card {v : Quotient (circleSetoid r₁ (cutPerm r₂ h₂ c)) //
    IsLakeEnd r₁ r₂ _ c v ∧ ∃ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x ∧ Quotient.mk _ x = v} ≤ 2
  /-- The arc holds at most one mark. -/
  marks : Nat.card {v : Quotient (circleSetoid r₁ (cutPerm r₂ h₂ c)) //
    IsLakeMark r₁ r₂ _ c m v ∧
      ∃ x, flagSetoid r₀ r₁ (cutPerm r₂ h₂ c) φ₀ x ∧ Quotient.mk _ x = v} ≤ 1

namespace IsBorderedSurface

variable {r₀ r₁ r₂ : Perm Φ}

/-- Four times the sides are the flags and those in the boundary. -/
theorem four_mul_numCircles_sides [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    4 * numCircles r₀ r₂ = Nat.card Φ + Nat.card {x // r₂ x = x} := by
  classical
  have h₁ := numCircles_double_add (a := r₀) h.invol₂ h.invol₀ h.ne₀
  have h₂ := h.isFlagSurface_double.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h₂
  omega

/-- A component is a surface with boundary. -/
theorem component (h : IsBorderedSurface r₀ r₁ r₂) (φ₀ : Φ) :
    IsBorderedSurface (FlagMove.componentPerm₀ r₀ r₁ r₂ φ₀)
      (FlagMove.componentPerm₁ r₀ r₁ r₂ φ₀) (FlagMove.componentPerm₂ r₀ r₁ r₂ φ₀) where
  invol₀ _ := Subtype.ext (h.invol₀ _)
  invol₁ _ := Subtype.ext (h.invol₁ _)
  invol₂ _ := Subtype.ext (h.invol₂ _)
  ne₀ _ e := h.ne₀ _ (congrArg Subtype.val e)
  ne₁ _ e := h.ne₁ _ (congrArg Subtype.val e)
  comm _ := Subtype.ext (h.comm _)
  ne₀₂ _ e := h.ne₀₂ _ (congrArg Subtype.val e)

/-- The points where a property of the flags in the boundary, alike at both ends of each side,
changes are even in number. -/
theorem even_card_changes [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) {A : Φ → Prop}
    (hA : ∀ x, r₂ x = x → A x → A (r₀ x)) :
    Even (Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      ∃ x y, Quotient.mk _ x = v ∧ Quotient.mk _ y = v ∧ r₂ x = x ∧ r₂ y = y ∧ A x ∧ ¬A y}) := by
  classical
  have := Fintype.ofFinite Φ
  let X := Finset.univ.filter fun x => r₂ x = x ∧ A x
  have hX : Even X.card := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun x _ => r₀ x)
      (fun _ _ => by rw [Nat.cast_one]; exact CharTwo.add_self_eq_zero _) (fun x _ _ => h.ne₀ x)
      (fun x hx => ?_) fun x _ => h.invol₀ x
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨h.fixed_apply₀ hx.1, hA x hx.1 hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Quotient.mk (circleSetoid r₁ r₂) x)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _, Finset.even_sum_iff_even_card_odd] at hX
  convert hX using 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, y, rfl, hy, hfx, hfy, hax, hay⟩
    suffices (X.filter fun z => Quotient.mk (circleSetoid r₁ r₂) z = Quotient.mk _ x) = {x} by
      rw [this, Finset.card_singleton]
      exact odd_one
    obtain ⟨z₀, -, huniq⟩ := existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ hfx
    ext z
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hfz, haz⟩, hz⟩ => by_contra fun hzx => hay ?_, ?_⟩
    have hy' : y = z₀ := huniq y ⟨fun e => hay (e ▸ hax), hfy, Setoid.symm' _ (Quotient.exact hy)⟩
    have hz' : z = z₀ := huniq z ⟨hzx, hfz, Setoid.symm' _ (Quotient.exact hz)⟩
    · rwa [hy', ← hz']
    · rintro rfl
      exact ⟨⟨hfx, hax⟩, rfl⟩
  · intro hodd
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hodd.pos
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨hfx, hax⟩, hxv⟩ := hx
    obtain ⟨y, ⟨hyx, hfy, hy⟩, huniq⟩ :=
      existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ hfx
    refine ⟨x, y, hxv, (Quotient.sound (Setoid.symm' _ hy)).trans hxv, hfx, hfy, hax, fun hay => ?_⟩
    suffices (X.filter fun z => Quotient.mk (circleSetoid r₁ r₂) z = v) = {x, y} by
      rw [this, Finset.card_pair hyx.symm] at hodd
      exact absurd hodd (by decide)
    ext z
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨hfz, _⟩, hz⟩ => ?_, ?_⟩
    · by_cases e : z = x
      · exact Or.inl e
      · exact Or.inr (huniq z ⟨e, hfz, Quotient.exact (hxv.trans hz.symm)⟩)
    · rintro (rfl | rfl)
      · exact ⟨⟨hfx, hax⟩, hxv⟩
      · exact ⟨⟨hfy, hay⟩, (Quotient.sound (Setoid.symm' _ hy)).trans hxv⟩

/-- On a component that is a disc a property of the flags in the boundary that does not change
is the same all round. -/
theorem forall_of_no_change [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) {A : Φ → Prop} {φ₀ : Φ}
    (hA : ∀ x, r₂ x = x → A x → A (r₀ x))
    (hχ : eulerChar (FlagMove.componentPerm₀ r₀ r₁ r₂ φ₀) (FlagMove.componentPerm₁ r₀ r₁ r₂ φ₀)
      (FlagMove.componentPerm₂ r₀ r₁ r₂ φ₀) = 1)
    (hno : ∀ x y, flagSetoid r₀ r₁ r₂ φ₀ x → r₂ x = x → r₂ y = y → circleSetoid r₁ r₂ x y →
      A x → A y)
    {x y : Φ} (hx : flagSetoid r₀ r₁ r₂ φ₀ x) (hy : flagSetoid r₀ r₁ r₂ φ₀ y) (hfx : r₂ x = x)
    (hfy : r₂ y = y) (hax : A x) : A y := by
  have hB := (h.component φ₀).boundarySetoid_of_eulerChar_eq_one
    (FlagMove.isConnected_component _ _ _ _) hχ (φ₀ := ⟨x, hx⟩) (ψ₀ := ⟨y, hy⟩)
    (Subtype.ext hfx) (Subtype.ext hfy)
  have key : ∀ u v, boundarySetoid (FlagMove.componentPerm₀ r₀ r₁ r₂ φ₀)
      (FlagMove.componentPerm₁ r₀ r₁ r₂ φ₀) (FlagMove.componentPerm₂ r₀ r₁ r₂ φ₀) u v →
      (A u.1 ↔ A v.1) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | hc⟩ := huv
      · refine ⟨hA _ (congrArg Subtype.val hu), fun e => ?_⟩
        have e' : A (r₀ (r₀ u.1)) := hA _ (congrArg Subtype.val hv) e
        rwa [h.invol₀] at e'
      · unfold FlagMove.componentPerm₁ FlagMove.componentPerm₂ at hc
        rw [FlagMove.circleSetoid_subtypePerm] at hc
        exact ⟨hno _ _ u.2 (congrArg Subtype.val hu) (congrArg Subtype.val hv) hc,
          hno _ _ v.2 (congrArg Subtype.val hv) (congrArg Subtype.val hu) (Setoid.symm' _ hc)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hB).1 hax

end IsBorderedSurface

/-- The quotient classes of two involutions on a component. -/
theorem numCircles_component [Finite Φ] {r₀ r₁ r₂ : Perm Φ} {φ₀ : Φ} {a b : Perm Φ}
    (ha : ∀ x, a x ∈ FlagMove.Component r₀ r₁ r₂ φ₀ ↔ x ∈ FlagMove.Component r₀ r₁ r₂ φ₀)
    (hb : ∀ x, b x ∈ FlagMove.Component r₀ r₁ r₂ φ₀ ↔ x ∈ FlagMove.Component r₀ r₁ r₂ φ₀) :
    numCircles (a.subtypePerm ha) (b.subtypePerm hb) =
      Nat.card {v : Quotient (circleSetoid a b) //
        ∃ x, flagSetoid r₀ r₁ r₂ φ₀ x ∧ Quotient.mk _ x = v} := by
  rw [numCircles, FlagMove.circleSetoid_subtypePerm]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x => ⟨Quotient.mk _ x.1, x.1, x.2, rfl⟩)
      fun x y hxy => Subtype.ext (Quotient.sound hxy)) ⟨?_, ?_⟩)
  · intro u v e
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    rename_i x y
    replace e : Quotient.mk (circleSetoid a b) x.1 = Quotient.mk _ y.1 := congrArg Subtype.val e
    refine Quotient.sound ?_
    exact (Quotient.exact e :)
  · rintro ⟨v, x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

namespace IsFlowOn

variable {r₀ r₁ r₂ : Perm Φ} {c L : Φ → ℤ}

/-- The value seen from the other polygon is the negative one. -/
theorem apply₂ (hf : IsFlowOn r₀ r₁ r₂ c L) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) {x : Φ} (hx : r₂ x ≠ x) :
    c (r₂ x) = -c x := by
  rw [hf.jump x hx, hf.jump (r₂ x) (fun e => hx (r₂.injective e)), h₂]
  ring

/-- A side is cut exactly when it is in the boundary or has a value. -/
theorem cutPerm_eq_self_iff (hf : IsFlowOn r₀ r₁ r₂ c L) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (x : Φ) :
    cutPerm r₂ h₂ c x = x ↔ r₂ x = x ∨ c x ≠ 0 := by
  rw [cutPerm_apply]
  by_cases hx : r₂ x = x
  · simp [hx]
  · simp only [hx, false_or, hf.apply₂ h₂ hx, neg_eq_zero, and_self]
    by_cases hc : c x = 0 <;> simp [hc, hx]

/-- The surface cut along the support is a surface with boundary. -/
theorem isBorderedSurface_cut (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂) :
    IsBorderedSurface r₀ r₁ (cutPerm r₂ h.invol₂ c) where
  invol₀ := h.invol₀
  invol₁ := h.invol₁
  invol₂ x := by
    by_cases hx : c x = 0 ∧ c (r₂ x) = 0
    · simp [cutPerm_apply, hx, h.invol₂]
    · simp [cutPerm_apply, hx]
  ne₀ := h.ne₀
  ne₁ := h.ne₁
  comm x := by
    have : c (r₂ (r₀ x)) = c (r₂ x) := by rw [← h.comm, hf.apply₀]
    simp only [cutPerm_apply, hf.apply₀, this]
    split <;> simp [h.comm]
  ne₀₂ x := by
    rw [cutPerm_apply]
    split
    · exact h.ne₀₂ x
    · exact h.ne₀ x

/-- Cutting joins no more. -/
theorem circleSetoid_cut_le (h₂ : ∀ φ, r₂ (r₂ φ) = φ) :
    circleSetoid r₁ (cutPerm r₂ h₂ c) ≤ circleSetoid r₁ r₂ :=
  circleSetoid_le (fun x => circleSetoid_left _ _ x) fun x => by
    rw [cutPerm_apply]
    split
    · exact circleSetoid_right _ _ x
    · exact Setoid.refl' _ _

/-- A corner of the cut surface has one level. -/
theorem level_eq (hf : IsFlowOn r₀ r₁ r₂ c L) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) {x y : Φ}
    (hxy : circleSetoid r₁ (cutPerm r₂ h₂ c) x y) : L x = L y := by
  refine circleSetoid_le (r := Setoid.ker L) (fun u => (hf.corner u).symm) (fun u => ?_) hxy
  show L u = L _
  rw [cutPerm_apply]
  split
  next hu =>
    by_cases h : r₂ u = u
    · rw [h]
    · have := hf.jump u h
      rw [hu.1] at this
      exact (sub_eq_zero.1 this.symm).symm
  next => rfl

end IsFlowOn

end NormalSurfaces.Knottedness

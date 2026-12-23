/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Skein.TangleLift
import Canon.Skein.TangleGluing

/-!
# The pieces of a stack of tangles

When a surface is cut along walls, a stated tangle of the surface is cut into stated tangles of
the pieces: its lifts (`Skein.StatedTangle.IsFaceLift`) for a family of maps into the surface,
its pieces (`Skein.StatedTangle.IsGluing`) for a surface glued from two, its cut
(`Skein.StatedTangle.IsSelfGluing`) for a surface glued to itself.  In each of the three shapes
the pieces of a stack of two tangles are exactly the stacks of the pieces of the two tangles, and
the empty tangle has the empty pieces only.  This is the set-theoretic half of the
multiplicativity of the splitting homomorphisms.

## Main statements

* `Skein.StatedTangle.isFaceLift_stack_iff`, `Skein.StatedTangle.isFaceLift_empty_iff`.
* `Skein.StatedTangle.isSelfGluing_stack_iff`, `Skein.StatedTangle.isSelfGluing_empty_iff`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {X : Set S} {X₁ : Set S₁} {L : Type*}

namespace StatedTangle

/-! ### Pieces of a stack along one map -/

section OneMap

variable {X₂ : Set S₂} (j : S₁ → S) (k : S₂ → S) {T T' : StatedTangle I X L}
  {Q Q' : StatedTangle I X₁ L} {P P' : StatedTangle I X₂ L}

/-- The preimage of the bands of a stack is the stack of the preimages of the bands. -/
theorem stack_fst_eq_preimage (hQ : Q.1.1 = Prod.map j id ⁻¹' T.1.1)
    (hQ' : Q'.1.1 = Prod.map j id ⁻¹' T'.1.1) :
    (Q.stack Q').1.1 = Prod.map j id ⁻¹' (T.stack T').1.1 := by
  rw [stack_fst, stack_fst, Height.preimage_layers, hQ, hQ']

/-- If the bands of a stack of two tangles are the preimage of the bands of a stack, the same
holds for the two layers. -/
theorem fst_eq_preimage_of_stack (h : (Q.stack Q').1.1 = Prod.map j id ⁻¹' (T.stack T').1.1) :
    Q.1.1 = Prod.map j id ⁻¹' T.1.1 ∧ Q'.1.1 = Prod.map j id ⁻¹' T'.1.1 := by
  rw [stack_fst, stack_fst, Height.preimage_layers] at h
  exact Height.layers_injective h

/-- The ends of a stack over the end locus carry the labels of the stack below exactly when
this holds for the two layers. -/
theorem stack_ends_iff (Y : Set S) (l : L) :
    (∀ p : S₁ × ℝ, j p.1 ∈ Y → (p ∈ (Q.stack Q').1.2 l ↔ (j p.1, p.2) ∈ (T.stack T').1.2 l)) ↔
      (∀ p : S₁ × ℝ, j p.1 ∈ Y → (p ∈ Q.1.2 l ↔ (j p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ p : S₁ × ℝ, j p.1 ∈ Y → (p ∈ Q'.1.2 l ↔ (j p.1, p.2) ∈ T'.1.2 l) := by
  simp only [stack_snd]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have := h (p.1, Height.up p.2) hp
      rwa [Height.mk_up_mem_layers, Height.mk_up_mem_layers] at this
    · have := h (p.1, Height.down p.2) hp
      rwa [Height.mk_down_mem_layers, Height.mk_down_mem_layers] at this
  · rintro ⟨h1, h2⟩ p hp
    rw [mem_union, mem_union, Height.mem_image_prodMap_id, Height.mem_image_prodMap_id,
      Height.mem_image_prodMap_id, Height.mem_image_prodMap_id]
    exact or_congr (exists_congr fun t => and_congr Iff.rfl (h1 (p.1, t) hp))
      (exists_congr fun t => and_congr Iff.rfl (h2 (p.1, t) hp))

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Ends of two stacks which are glued to each other carry the same labels exactly when this
holds for the two layers. -/
theorem stack_glued_iff (l : L) :
    (∀ (p : S₁ × ℝ) (q : S₂ × ℝ), j p.1 = k q.1 → p.2 = q.2 →
        (p ∈ (Q.stack Q').1.2 l ↔ q ∈ (P.stack P').1.2 l)) ↔
      (∀ (p : S₁ × ℝ) (q : S₂ × ℝ), j p.1 = k q.1 → p.2 = q.2 →
        (p ∈ Q.1.2 l ↔ q ∈ P.1.2 l)) ∧
      ∀ (p : S₁ × ℝ) (q : S₂ × ℝ), j p.1 = k q.1 → p.2 = q.2 →
        (p ∈ Q'.1.2 l ↔ q ∈ P'.1.2 l) := by
  simp only [stack_snd]
  constructor
  · intro h
    refine ⟨fun p q hpq ht => ?_, fun p q hpq ht => ?_⟩
    · have := h (p.1, Height.up p.2) (q.1, Height.up q.2) hpq (by rw [ht])
      rwa [Height.mk_up_mem_layers, Height.mk_up_mem_layers] at this
    · have := h (p.1, Height.down p.2) (q.1, Height.down q.2) hpq (by rw [ht])
      rwa [Height.mk_down_mem_layers, Height.mk_down_mem_layers] at this
  · rintro ⟨h1, h2⟩ p q hpq ht
    rw [mem_union, mem_union, Height.mem_image_prodMap_id, Height.mem_image_prodMap_id,
      Height.mem_image_prodMap_id, Height.mem_image_prodMap_id, ht]
    exact or_congr (exists_congr fun t => and_congr Iff.rfl (h1 (p.1, t) (q.1, t) hpq rfl))
      (exists_congr fun t => and_congr Iff.rfl (h2 (p.1, t) (q.1, t) hpq rfl))

/-- A stated tangle whose bands are the preimage of the bands of a stack is a stack. -/
theorem exists_eq_stack_of_fst_eq_preimage {Q : StatedTangle I X₁ L}
    (h : Q.1.1 = Prod.map j id ⁻¹' (T.stack T').1.1) :
    ∃ Q₁ Q₂ : StatedTangle I X₁ L, Q = Q₁.stack Q₂ :=
  Q.exists_eq_stack fun p hp => by
    rw [h] at hp
    exact Height.snd_ne_zero_of_mem_layers (p := Prod.map j id p) hp

end OneMap

/-! ### The three shapes of cuts -/

section Shapes

/-- **The lifts of a stack are the stacks of the lifts**, for the lifts along a family of
maps. -/
theorem isFaceLift_stack_iff {F : Type*} (j : F → S₁ → S) (T T' : StatedTangle I X L)
    (Q : F → StatedTangle I X₁ L) :
    IsFaceLift j (T.stack T') Q ↔ ∃ Q₁ Q₂ : F → StatedTangle I X₁ L,
      IsFaceLift j T Q₁ ∧ IsFaceLift j T' Q₂ ∧ Q = fun f => (Q₁ f).stack (Q₂ f) := by
  constructor
  · rintro ⟨hb, he, hg⟩
    choose Q₁ Q₂ hQ using fun f => exists_eq_stack_of_fst_eq_preimage (j f) (hb f)
    obtain rfl : Q = fun f => (Q₁ f).stack (Q₂ f) := funext hQ
    exact ⟨Q₁, Q₂, ⟨fun f => (fst_eq_preimage_of_stack (j f) (hb f)).1,
        fun f l => ((stack_ends_iff (j f) X l).1 (he f l)).1,
        fun f g l => ((stack_glued_iff (j f) (j g) l).1 (hg f g l)).1⟩,
      ⟨fun f => (fst_eq_preimage_of_stack (j f) (hb f)).2,
        fun f l => ((stack_ends_iff (j f) X l).1 (he f l)).2,
        fun f g l => ((stack_glued_iff (j f) (j g) l).1 (hg f g l)).2⟩, rfl⟩
  · rintro ⟨Q₁, Q₂, ⟨hb₁, he₁, hg₁⟩, ⟨hb₂, he₂, hg₂⟩, rfl⟩
    exact ⟨fun f => stack_fst_eq_preimage (j f) (hb₁ f) (hb₂ f),
      fun f l => (stack_ends_iff (j f) X l).2 ⟨he₁ f l, he₂ f l⟩,
      fun f g l => (stack_glued_iff (j f) (j g) l).2 ⟨hg₁ f g l, hg₂ f g l⟩⟩

/-- The only lift of the empty tangle is the family of empty tangles. -/
theorem isFaceLift_empty_iff {F : Type*} (j : F → S₁ → S) (Q : F → StatedTangle I X₁ L) :
    IsFaceLift j (empty I X L) Q ↔ Q = fun _ => empty I X₁ L := by
  constructor
  · rintro ⟨hb, -, -⟩
    exact funext fun f => (Q f).eq_empty_of_fst_eq (by rw [hb f]; rfl)
  · rintro rfl
    exact ⟨fun f => rfl, fun f l p _ => Iff.rfl, fun f g l p q _ _ => Iff.rfl⟩

/-- **The cut of a stack is the stack of the cuts**, for a surface glued to itself. -/
theorem isSelfGluing_stack_iff (j : S₁ → S) (T T' : StatedTangle I (I.boundary S) L)
    (Q : StatedTangle I (I.boundary S₁) L) :
    IsSelfGluing j (T.stack T') Q ↔ ∃ P P' : StatedTangle I (I.boundary S₁) L,
      IsSelfGluing j T P ∧ IsSelfGluing j T' P' ∧ Q = P.stack P' := by
  constructor
  · rintro ⟨hj, hb, he, hg⟩
    obtain ⟨P, P', rfl⟩ := exists_eq_stack_of_fst_eq_preimage j hb
    exact ⟨P, P', ⟨hj, (fst_eq_preimage_of_stack j hb).1,
        fun l => ((stack_ends_iff j _ l).1 (he l)).1,
        fun l => ((stack_glued_iff j j l).1 (hg l)).1⟩,
      ⟨hj, (fst_eq_preimage_of_stack j hb).2, fun l => ((stack_ends_iff j _ l).1 (he l)).2,
        fun l => ((stack_glued_iff j j l).1 (hg l)).2⟩, rfl⟩
  · rintro ⟨P, P', ⟨hj, hb, he, hg⟩, ⟨-, hb', he', hg'⟩, rfl⟩
    exact ⟨hj, stack_fst_eq_preimage j hb hb', fun l => (stack_ends_iff j _ l).2 ⟨he l, he' l⟩,
      fun l => (stack_glued_iff j j l).2 ⟨hg l, hg' l⟩⟩

/-- The only cut of the empty tangle is the empty tangle. -/
theorem isSelfGluing_empty_iff (j : S₁ → S) (Q : StatedTangle I (I.boundary S₁) L) :
    IsSelfGluing j (empty I (I.boundary S) L) Q ↔
      IsBoundarySelfGluing I j ∧ Q = empty I (I.boundary S₁) L := by
  constructor
  · rintro ⟨hj, hb, -, -⟩
    exact ⟨hj, Q.eq_empty_of_fst_eq (by rw [hb]; rfl)⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨hj, rfl, fun l p _ => Iff.rfl, fun l p q _ _ => Iff.rfl⟩

end Shapes

end StatedTangle

end Skein

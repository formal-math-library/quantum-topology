import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Counting classes under two involutions

For two involutions the class of a point consists of the points met by applying them alternately,
so classes can be counted as the points that are least on their alternating path. This is how the
state circles of small diagrams are computed.
-/

open Finset Function

namespace Canon

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The class of `x` under two involutions is the alternating path through `x`. -/
theorem generatedSetoid_iff_alternating {f g : α → α} (hf : Involutive f) (hg : Involutive g)
    {x y : α} : generatedSetoid f g x y ↔
      ∃ i < Fintype.card α, y = (g ∘ f)^[i] x ∨ y = f ((g ∘ f)^[i] x) := by
  constructor
  · intro h
    set h' := g ∘ f
    have hinj : Injective h' := hg.injective.comp hf.injective
    have hper : minimalPeriod h' x ≤ Fintype.card α := minimalPeriod_le_card
    have hpos : 0 < minimalPeriod h' x :=
      minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
    -- the path is closed under both maps
    have red : ∀ i, (g ∘ f)^[i] x = (g ∘ f)^[i % minimalPeriod h' x] x := fun i =>
      (iterate_mod_minimalPeriod_eq).symm
    let P : α → Prop := fun y => ∃ i, y = h'^[i] x ∨ y = f (h'^[i] x)
    have hPf : ∀ y, P y → P (f y) := by
      rintro y ⟨i, rfl | rfl⟩
      · exact ⟨i, .inr rfl⟩
      · exact ⟨i, .inl (hf _)⟩
    have hPg : ∀ y, P y → P (g y) := by
      rintro y ⟨i, rfl | rfl⟩
      · obtain ⟨j, hj⟩ : ∃ j, h'^[i] x = h'^[j + 1] x := by
          refine ⟨i + minimalPeriod h' x - 1, ?_⟩
          rw [Nat.sub_add_cancel (by omega), iterate_add_minimalPeriod_eq]
        refine ⟨j, .inr ?_⟩
        rw [hj, iterate_succ_apply']
        exact hg _
      · exact ⟨i + 1, .inl (iterate_succ_apply' h' i x).symm⟩
    have key : ∀ a b, generatedSetoid f g a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | rel a b r =>
        rcases r with rfl | rfl
        · exact ⟨hPf a, fun hb => hf a ▸ hPf _ hb⟩
        · exact ⟨hPg a, fun hb => hg a ▸ hPg _ hb⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ i1 i2 => exact i1.trans i2
    obtain ⟨i, hi⟩ := (key x y h).1 ⟨0, .inl rfl⟩
    refine ⟨i % minimalPeriod h' x, lt_of_lt_of_le (Nat.mod_lt _ hpos) hper, ?_⟩
    rwa [← red i]
  · rintro ⟨i, -, hy⟩
    have hi : generatedSetoid f g x ((g ∘ f)^[i] x) := by
      clear hy
      induction i with
      | zero => exact .refl _
      | succ i ih =>
        rw [iterate_succ_apply', comp_apply]
        exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
    rcases hy with rfl | rfl
    · exact hi
    · exact .trans _ _ _ hi (.rel _ _ (.inl rfl))

/-- The classes under two injective maps are as many as the points that are least, in the order
given by `key`, in their classes. -/
theorem numClassesUnder_eq_card_filter {f g : α → α} (hf : Injective f) (hg : Injective g)
    (key : α → ℕ) (hkey : Injective key) :
    numClassesUnder f g =
      (univ.filter fun x => ∀ y ∈ closureUnder f g x, key x ≤ key y).card := by
  have hmem : ∀ {x y}, y ∈ closureUnder f g x ↔ generatedSetoid f g x y :=
    mem_closureUnder_iff hf hg
  rw [numClassesUnder]
  refine (card_bij (fun x _ => closureUnder f g x) (fun x _ => mem_image_of_mem _ (mem_univ x))
    (fun x hx y hy h => hkey ?_) fun C hC => ?_).symm
  · have hxy : y ∈ closureUnder f g x := h ▸ hmem.2 (.refl y)
    have hyx : x ∈ closureUnder f g y := h ▸ hmem.2 (.refl x)
    exact le_antisymm ((mem_filter.1 hx).2 y hxy) ((mem_filter.1 hy).2 x hyx)
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hC
    obtain ⟨x, hx, hmin⟩ := exists_min_image (closureUnder f g a) key ⟨a, hmem.2 (.refl a)⟩
    have hax := hmem.1 hx
    have he : closureUnder f g x = closureUnder f g a := by
      ext z
      simp only [hmem]
      exact ⟨fun hz => .trans _ _ _ hax hz, fun hz => .trans _ _ _ (.symm _ _ hax) hz⟩
    exact ⟨x, mem_filter.2 ⟨mem_univ _, he ▸ hmin⟩, he⟩

/-- The classes under two involutions are as many as the points that are least, in the order
given by `key`, on their alternating paths. -/
theorem numClassesUnder_eq_card_least {f g : α → α} (hf : Involutive f) (hg : Involutive g)
    (key : α → ℕ) (hkey : Injective key) :
    numClassesUnder f g = (univ.filter fun x => ∀ i : Fin (Fintype.card α),
      key x ≤ key ((g ∘ f)^[i] x) ∧ key x ≤ key (f ((g ∘ f)^[i] x))).card := by
  have hmem : ∀ {x y}, y ∈ closureUnder f g x ↔ generatedSetoid f g x y :=
    mem_closureUnder_iff hf.injective hg.injective
  have least : ∀ x, (∀ i : Fin (Fintype.card α),
      key x ≤ key ((g ∘ f)^[i] x) ∧ key x ≤ key (f ((g ∘ f)^[i] x))) ↔
      ∀ y ∈ closureUnder f g x, key x ≤ key y := by
    intro x
    simp only [hmem, generatedSetoid_iff_alternating hf hg]
    constructor
    · rintro h y ⟨i, hi, rfl | rfl⟩
      exacts [(h ⟨i, hi⟩).1, (h ⟨i, hi⟩).2]
    · exact fun h i => ⟨h _ ⟨i, i.2, .inl rfl⟩, h _ ⟨i, i.2, .inr rfl⟩⟩
  rw [filter_congr fun x _ => least x,
    numClassesUnder_eq_card_filter hf.injective hg.injective key hkey]

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The circles of a state, counted by their least slots. -/
theorem stateCircles_eq_card_least (B : Finset (Fin D.numCrossings)) :
    D.stateCircles B = (univ.filter fun x : Fin D.numCrossings × Fin 4 =>
      ∀ i : Fin (Fintype.card (Fin D.numCrossings × Fin 4)),
        (4 * x.1.val + x.2.val) ≤ (fun y : Fin D.numCrossings × Fin 4 => 4 * y.1.val + y.2.val)
            ((D.smoothPartner B ∘ D.edge)^[i] x) ∧
        (4 * x.1.val + x.2.val) ≤ (fun y : Fin D.numCrossings × Fin 4 => 4 * y.1.val + y.2.val)
            (D.edge ((D.smoothPartner B ∘ D.edge)^[i] x))).card + D.numFreeCircles := by
  rw [stateCircles, numClassesUnder_eq_card_least D.edge_edge (D.smoothPartner_involutive B)
    (fun y : Fin D.numCrossings × Fin 4 => 4 * y.1.val + y.2.val)]
  rintro ⟨⟨a, _⟩, ⟨s, _⟩⟩ ⟨⟨b, _⟩, ⟨t, _⟩⟩ h


  simp only [Prod.mk.injEq, Fin.mk.injEq] at h ⊢
  omega

/-- A diagram with a crossing or a free circle has a circle in every state. -/
theorem one_le_stateCircles (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0)
    (B : Finset (Fin D.numCrossings)) : 1 ≤ D.stateCircles B := by
  rcases h with h | h
  · have : 0 < numClassesUnder D.edge (D.smoothPartner B) :=
      card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨0, Nat.pos_of_ne_zero h⟩, 0))⟩
    unfold stateCircles; omega
  · unfold stateCircles; omega

end UnorientedDiagram

end Canon

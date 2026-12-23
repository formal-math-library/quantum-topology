import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.StackFamily

/-!
# Contracting several smoothed crossings

Contractions compose, and smoothing crossings keeps planarity. So any set of crossings with a
smoothing at each is contracted in some planar code.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

variable {D D' D'' : UnorientedDiagram} {e : Fin D'.numCrossings → Fin D.numCrossings}
  {g : Fin D''.numCrossings → Fin D'.numCrossings} {π₀ : Fin D.numCrossings → Fin 3}

/-- Without turns a kept slot only has its crossing renamed. -/
theorem turnedSlot_zero {n n' : ℕ} (e : Fin n' → Fin n) (y : Fin n' × Fin 4) :
    turnedSlot e (fun _ => 0) y = Prod.map e id y := by
  simp [turnedSlot, Prod.map]

/-- Without turns resolving commutes with renaming the crossings. -/
theorem map_resolve_zero (e : Fin D'.numCrossings → Fin D.numCrossings)
    (π : Fin D.numCrossings → Fin 3) (y : Fin D'.numCrossings × Fin 4) :
    turnedSlot e (fun _ => 0) (D'.resolve (π ∘ e) y) = D.resolve π
      (turnedSlot e (fun _ => 0) y) := by
  simp [turnedSlot, resolve]

/-- Contractions without turns compose. -/
theorem IsContraction.trans (h : D.IsContraction D' e (fun _ => 0) π₀)
    (h' : D'.IsContraction D'' g (fun _ => 0) (π₀ ∘ e)) :
    D.IsContraction D'' (e ∘ g) (fun _ => 0) π₀ := by
  classical
  have hle : generatedSetoid D.edge (D.outsidePass e π₀) ≤
      generatedSetoid D.edge (D.outsidePass (e ∘ g) π₀) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · by_cases hx : ∃ c, e c = x.1
      · simp only [outsidePass, if_pos hx]; exact .refl _
      · refine .rel _ _ (Or.inr ?_)
        have : ¬ ∃ c, (e ∘ g) c = x.1 := fun ⟨c, hc⟩ => hx ⟨g c, hc⟩
        simp only [outsidePass, if_neg hx, if_neg this]
  refine .of_resolveCircles (h.injective.comp h'.injective) (fun y => ?_) (π := π₀)
    (fun _ _ => rfl) (π' := π₀ ∘ (e ∘ g)) (map_resolve_zero (e ∘ g) π₀) ?_
  · have hslot : ∀ y, turnedSlot (e ∘ g) (fun _ => 0) y =
        turnedSlot e (fun _ => 0) (turnedSlot g (fun _ => 0) y) := fun y => by simp [turnedSlot]
    rw [hslot, hslot]
    refine generatedSetoid_map (turnedSlot e fun _ => 0) (fun x => hle (h.rel x)) (fun x => ?_)
      (h'.rel y)
    by_cases hx : ∃ c, g c = x.1
    · simp only [outsidePass, if_pos hx]; exact .refl _
    · refine .rel _ _ (Or.inr ?_)
      have : ¬ ∃ c, (e ∘ g) c = (turnedSlot e (fun _ => 0) x).1 := fun ⟨c, hc⟩ =>
        hx ⟨c, h.injective hc⟩
      simp only [outsidePass, if_neg hx, if_neg this, map_resolve_zero]
  · have h₁ := h.resolveCircles_add (π := π₀) fun _ _ => rfl
    have h₂ := h'.resolveCircles_add (π := π₀ ∘ e) fun _ _ => rfl
    have e₁ : h.state π₀ = π₀ ∘ e := funext fun c => by
      simp [IsContraction.state, SkeinState.pullState, isOddTurn]
    have e₂ : h'.state (π₀ ∘ e) = π₀ ∘ (e ∘ g) := funext fun c => by
      simp [IsContraction.state, SkeinState.pullState, isOddTurn]
    rw [e₁] at h₁
    rw [e₂] at h₂
    omega

/-- Smoothed crossings are contracted in a planar code. -/
theorem IsPlanar.exists_isContraction (hD : D.IsPlanar) (S : Finset (Fin D.numCrossings))
    (π₀ : Fin D.numCrossings → Fin 3) (hπ : ∀ x ∈ S, π₀ x ≠ 2) :
    ∃ (E : UnorientedDiagram) (f : Fin E.numCrossings → Fin D.numCrossings),
      E.IsPlanar ∧ D.IsContraction E f (fun _ => 0) π₀ ∧ ∀ x, x ∈ Set.range f ↔ x ∉ S := by
  induction S using Finset.induction with
  | empty =>
    exact ⟨D, id, hD, isContraction_of_equiv (Equiv.refl (Fin D.numCrossings)) _ _
      (fun y => by simp [turnedSlot]) rfl, fun x => by simp⟩
  | @insert c S hc ih =>
    obtain ⟨E, f, hE, hf, hrange⟩ := ih fun x hx => hπ x (mem_insert_of_mem hx)
    obtain ⟨c', rfl⟩ := (hrange c).2 hc
    obtain ⟨b, hb⟩ : ∃ b : Bool, π₀ (f c') = if b then 1 else 0 := by
      have : ∀ j : Fin 3, j ≠ 2 → ∃ b : Bool, j = if b then 1 else 0 := by decide
      exact this _ (hπ _ (mem_insert_self _ _))
    have hu : ∀ y, y ∈ Set.range (E.unskip c') ↔ y ≠ c' := fun y =>
      ⟨fun ⟨d, hd⟩ => hd ▸ ((skipEquiv c').symm d).2,
        fun hy => ⟨skipEquiv c' ⟨y, hy⟩, by simp [unskip]⟩⟩
    have hsm := isContraction_smooth (D := E) c' b
    have hsm' : E.IsContraction (E.smooth c' b) (E.unskip c') (fun _ => 0) (π₀ ∘ f) := by
      have : E.outsidePass (E.unskip c') (fun _ => if b then 1 else 0) =
          E.outsidePass (E.unskip c') (π₀ ∘ f) := funext fun x => by
        by_cases hx : ∃ d, E.unskip c' d = x.1
        · simp only [outsidePass, if_pos hx]
        · have : x.1 = c' := by_contra fun h => hx ((hu _).2 h)
          simp only [outsidePass, resolve, comp_apply, this, hb]
      exact ⟨hsm.injective, this ▸ hsm.rel, this ▸ hsm.numFreeCircles⟩
    refine ⟨_, f ∘ E.unskip c', hE.smooth c' b, hf.trans hsm', fun x => ?_⟩
    rw [mem_insert, not_or, ← hrange]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨fun h => (hu _).1 ⟨d, rfl⟩ (hf.injective h), ⟨_, rfl⟩⟩
    · rintro ⟨hne, y, rfl⟩
      obtain ⟨d, rfl⟩ := (hu y).2 fun h => hne (h ▸ rfl)
      exact ⟨d, rfl⟩

end UnorientedDiagram

end Canon

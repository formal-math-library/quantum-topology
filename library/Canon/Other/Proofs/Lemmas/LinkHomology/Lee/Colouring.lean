import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Slots

/-!
# Colourings of the edges of a diagram

In Lee's basis a resolution with coloured circles is the same as a colouring of the edges of the
diagram that each crossing allows. The colourings that survive to homology are those that change
colour along every strand at every crossing. A checkerboard shading together with the orientation
gives one of them, and they form a torsor under the colourings of the components.
-/

open Finset

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- A colouring of the slots that is constant on edges and changes through every crossing. -/
def IsAlternatingColouring (col : Fin D.numCrossings × Fin 4 → Bool) : Prop :=
  (∀ x, col (D.edge x) = col x) ∧ ∀ x, col (D.opposite x) = !col x

instance : DecidablePred D.IsAlternatingColouring :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

variable {D}

lemma IsAlternatingColouring.comp_not {col : Fin D.numCrossings × Fin 4 → Bool}
    (h : D.IsAlternatingColouring col) : D.IsAlternatingColouring fun x => !col x :=
  ⟨fun x => by simp [h.1 x], fun x => by simp [h.2 x]⟩

/-- Colourings with one given member correspond to colourings of the strand classes. -/
noncomputable def alternatingColouringEquiv {col₀ : Fin D.numCrossings × Fin 4 → Bool}
    (h₀ : D.IsAlternatingColouring col₀) :
    {col // D.IsAlternatingColouring col} ≃
      (Quotient (generatedSetoid D.edge D.opposite) → Bool) where
  toFun col := Quotient.lift (fun x => xor (col.1 x) (col₀ x)) fun x y h => by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · simp [col.2.1 x, h₀.1 x]
      · simp [col.2.2 x, h₀.2 x]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  invFun f := ⟨fun x => xor (f (Quotient.mk _ x)) (col₀ x), by
    constructor
    · intro x
      simp only
      rw [h₀.1, Quotient.sound (s := generatedSetoid D.edge D.opposite) (b := x)
        (.symm _ _ (.rel _ _ (Or.inl rfl)))]
    · intro x
      simp only
      rw [h₀.2, Quotient.sound (s := generatedSetoid D.edge D.opposite) (b := x)
        (.symm _ _ (.rel _ _ (Or.inr rfl))), Bool.xor_not]⟩
  left_inv col := by
    ext x
    simp
  right_inv f := by
    funext q
    induction q using Quotient.ind with | _ x => simp

/-- If one colouring alternates, there are two for each class of strands. -/
theorem card_alternatingColouring {col₀ : Fin D.numCrossings × Fin 4 → Bool}
    (h₀ : D.IsAlternatingColouring col₀) :
    Fintype.card {col // D.IsAlternatingColouring col} = 2 ^ numClassesUnder D.edge D.opposite := by
  rw [numClassesUnder_eq_card_quotient D.edge_injective (D.opposite_involutive).injective,
    ← Nat.card_eq_fintype_card, Nat.card_congr (alternatingColouringEquiv h₀), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

variable {D} {shade : Fin D.numCrossings × Fin 4 → Bool}

lemma shade_opposite (hturn : ∀ x, shade (D.turn x) = !shade x) (x : Fin D.numCrossings × Fin 4) :
    shade (D.opposite x) = shade x := by
  have h : D.opposite x = D.turn (D.turn x) := by
    obtain ⟨c, s⟩ := x
    simp only [UnorientedDiagram.opposite, UnorientedDiagram.turn, Prod.mk.injEq, true_and]
    revert s
    decide
  rw [h, hturn, hturn, Bool.not_not]

/-- A shading and the orientation give the colouring of the oriented resolution. -/
lemma isAlternatingColouring_xor (hedge : ∀ x, shade (D.edge x) = !shade x)
    (hturn : ∀ x, shade (D.turn x) = !shade x) :
    D.IsAlternatingColouring fun x => xor (shade x) (D.isOutgoing x) :=
  ⟨fun x => by simp only; rw [hedge, D.isOutgoing_edge]; cases shade x <;> simp,
    fun x => by simp only; rw [shade_opposite hturn, D.isOutgoing_opposite, Bool.xor_not]⟩

/-- In that colouring the two slots joined by the oriented smoothing of a crossing agree. -/
lemma xor_isOutgoing_smoothPartner (hturn : ∀ x, shade (D.turn x) = !shade x)
    (x : Fin D.numCrossings × Fin 4) :
    xor (shade (D.smoothPartner (univ.filter fun c => D.isPositive c = false) x))
        (D.isOutgoing (D.smoothPartner (univ.filter fun c => D.isPositive c = false) x)) =
      xor (shade x) (D.isOutgoing x) := by
  obtain ⟨c, s⟩ := x
  have h : ∀ t, shade (c, t + 1) = !shade (c, t) := fun t => hturn (c, t)
  have h1 : shade (c, 1) = !shade (c, 0) := h 0
  have h2 : shade (c, 2) = shade (c, 0) := by
    have : shade (c, 2) = !shade (c, 1) := h 1
    rw [this, h1, Bool.not_not]
  have h3 : shade (c, 3) = !shade (c, 0) := by
    have : shade (c, 3) = !shade (c, 2) := h 2
    rw [this, h2]
  cases hp : D.isPositive c <;> fin_cases s <;>
    simp [UnorientedDiagram.smoothPartner, isOutgoing, hp, h1, h2, h3]

end LinkDiagram

end Canon

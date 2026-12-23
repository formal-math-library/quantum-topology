import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints

/-!
# The Alexander numbering of a planar diagram

The left sides of the edges of a planar oriented diagram have winding numbers: the number of
circles of the oriented resolution that have the place on their left. They are constant along
edges and along the oriented resolution, and at each crossing the left strand has one more than
the right one. So along a circle of any state they change by one at each disorientation mark, up
on the side of the mark that it points away from.

## Main results

* `ClarkMorrisonWalker.exists_isAlexanderNumbering`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open Function Relation
open VirtualTangleDiagram (ofLinkDiagram)

variable (D : LinkDiagram)

/-- A numbering of the slots by integers: constant along edges and along the oriented resolution,
one more on the left strand of a crossing than on the right one. -/
structure IsAlexanderNumbering (α : Fin D.numCrossings × Fin 4 → ℤ) : Prop where
  /-- An edge has one number. -/
  edge : ∀ x, α (D.edge x) = α x
  /-- An arc of an oriented resolution has one number. -/
  markStop : ∀ B x, α (markStop D B x) = α x
  /-- The side of a mark that it points away from has one more. -/
  markSlot : ∀ B (m : StateMark D B), α (markSlot D B m false) = α (markSlot D B m true) + 1

variable {D}

/-- An arc of the oriented resolution runs from an incoming slot to an outgoing one, next to it
round the crossing. -/
theorem orientedPartner_cases (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (orientedPartner D x) = !D.isOutgoing x ∧
      (orientedPartner D x = D.turn x ∨ D.turn (orientedPartner D x) = x) := by
  obtain ⟨c, s⟩ := x
  cases h : D.isPositive c <;> fin_cases s <;>
    simp [orientedPartner, UnorientedDiagram.smoothPartner, h, LinkDiagram.isOutgoing,
      UnorientedDiagram.turn]

/-- A planar diagram has an Alexander numbering. -/
theorem exists_isAlexanderNumbering (hD : (ofLinkDiagram D).IsPlanar) :
    ∃ α, IsAlexanderNumbering D α := by
  let Slot := Fin D.numCrossings × Fin 4
  let r : Setoid Slot := generatedSetoid D.edge (orientedPartner D)
  let g : Quotient r → Slot → ZMod 2 := fun C x => if Quotient.mk r x = C then 1 else 0
  have hge : ∀ C x, g C (D.edge x) = g C x := fun C x => by
    have : Quotient.mk r (D.edge x) = Quotient.mk r x :=
      (Quotient.sound (s := r) (EqvGen.rel x (D.edge x) (Or.inl rfl))).symm
    simp only [g, this]
  have hgo : ∀ C x, g C (orientedPartner D x) = g C x := fun C x => by
    have : Quotient.mk r (orientedPartner D x) = Quotient.mk r x :=
      (Quotient.sound (s := r) (EqvGen.rel x (orientedPartner D x) (Or.inr rfl))).symm
    simp only [g, this]
  have hF : ∀ C, ∃ F : Slot → ZMod 2,
      (∀ x, F (D.turn x) = F x + g C x) ∧ ∀ x, F (D.edge x) = F x + g C x := by
    intro C
    obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction (g := Sum.elim (g C) fun _ => 0)
      (by rintro (x | i) <;> [exact hge C x; exact i.elim0])
      (fun (c : Fin D.numCrossings) => by
        have h0 := hgo C (c, 0)
        have h2 := hgo C (c, 2)
        have key : ∀ u v : ZMod 2, u + u + v + v = 0 ∧ u + v + v + u = 0 := by decide
        show ∑ s : Fin 4, g C (c, s) = 0
        cases hp : D.isPositive c <;>
          simp [orientedPartner, UnorientedDiagram.smoothPartner, hp] at h0 h2 <;>
          rw [Fin.sum_univ_four, h0, h2] <;> simp [key])
      (by simp)
    exact ⟨fun x => F (Sum.inl x), fun x => hturn (Sum.inl x), fun x => hedge (Sum.inl x)⟩
  choose F hturn hedge using hF
  let L : Quotient r → Slot → ZMod 2 := fun C x =>
    if D.isOutgoing x then F C (D.turn x) else F C x
  have hLe : ∀ C x, L C (D.edge x) = L C x := by
    intro C x
    simp only [L, D.isOutgoing_edge]
    cases D.isOutgoing x
    · simp [hturn, hedge, hge, add_assoc, CharTwo.add_self_eq_zero]
    · simp [hturn, hedge]
  have hLo : ∀ C x, L C (orientedPartner D x) = L C x := by
    intro C x
    obtain ⟨hout, h⟩ := orientedPartner_cases x
    simp only [L, hout]
    cases hx : D.isOutgoing x <;> rcases h with h | h
    · rw [h, if_pos (by simp), if_neg (by simp), hturn, ← h, hgo, h, hturn, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · simp [h]
    · simp [h]
    · have e := hturn C (orientedPartner D x)
      rw [h, hgo] at e
      rw [if_neg (by simp), if_pos (by simp), hturn, e, add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
  let l : Quotient r → ZMod 2 := fun C => L C C.out
  have hl : ∀ x, L (Quotient.mk r x) x = l (Quotient.mk r x) := by
    intro x
    have hinv : ∀ C, r ≤ Setoid.ker (L C) := fun C => Setoid.eqvGen_le <| by
      rintro a b (rfl | rfl)
      exacts [(hLe C a).symm, (hLo C a).symm]
    exact hinv _ (Quotient.exact (Quotient.out_eq (Quotient.mk r x))).symm
  let α : Slot → ℤ := fun x => ∑ C, if L C x = l C then 1 else 0
  have hαo : ∀ x, α (orientedPartner D x) = α x := fun x =>
    Finset.sum_congr rfl fun C _ => by rw [hLo]
  refine ⟨α, fun x => Finset.sum_congr rfl fun C _ => by rw [hLe], fun B x => ?_, fun B m => ?_⟩
  · by_cases h : IsDisorientedAt D B x.1
    · rw [ClarkMorrisonWalker.markStop, if_pos h]
    · rw [markStop_eq_orientedPartner h, hαo]
  -- both strands at the crossing of the mark, by the slots where they enter
  obtain ⟨⟨c, hc⟩, t⟩ := m
  let a : Slot := (c, if D.isPositive c then 3 else 0)
  let b : Slot := (c, if D.isPositive c then 0 else 1)
  have key : α (ClarkMorrisonWalker.markSlot D B (⟨c, hc⟩, t) false) = α a ∧
      α (ClarkMorrisonWalker.markSlot D B (⟨c, hc⟩, t) true) = α b := by
    cases hp : D.isPositive c <;> cases t <;>
      refine ⟨?_, ?_⟩ <;> simp only [a, b, ClarkMorrisonWalker.markSlot, hp, cond_true,
        cond_false, if_true, Bool.false_eq_true, if_false] <;>
      first
        | rfl
        | (rw [← hαo]; simp [orientedPartner, UnorientedDiagram.smoothPartner, hp])
  rw [key.1, key.2]
  have hab : D.turn a = b ∧ D.isOutgoing a = false ∧ D.isOutgoing b = false := by
    cases hp : D.isPositive c <;>
      simp [a, b, hp, LinkDiagram.isOutgoing, UnorientedDiagram.turn]
  have hLab : ∀ C, L C b = L C a + g C a := fun C => by
    simp only [L, hab.2.1, hab.2.2, Bool.false_eq_true, if_false]
    rw [← hab.1, hturn]
  have hne : Quotient.mk r a ≠ Quotient.mk r b := fun e => by
    have h := hLab (Quotient.mk r a)
    rw [hl, e, hl] at h
    simp [g, e] at h
  have hterm : ∀ C, (if L C a = l C then (1 : ℤ) else 0) =
      (if L C b = l C then 1 else 0) + if Quotient.mk r a = C then 1 else 0 := by
    intro C
    by_cases hC : Quotient.mk r a = C
    · subst hC
      rw [hLab, hl]
      simp [g]
    · have : g C a = 0 := if_neg hC
      simp [hLab, this, hC]
  show ∑ C, _ = (∑ C, _) + 1
  rw [Finset.sum_congr rfl fun C _ => hterm C, Finset.sum_add_distrib]
  simp

end Canon.ClarkMorrisonWalker

end

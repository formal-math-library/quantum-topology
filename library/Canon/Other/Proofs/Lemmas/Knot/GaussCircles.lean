import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Slots

/-!
# Circles of Gauss diagrams

The circles of a Gauss diagram are the orbits of its successor map, and they correspond to the
components of the diagram code.
-/

namespace Canon

namespace GaussDiagram

variable (G G' : GaussDiagram)

/-- The equivalence of lying on one circle. -/
abbrev circleSetoid : Setoid (Fin G.numArrows × Bool) := generatedSetoid G.next id

lemma numCircles_eq_card_quotient :
    G.numCircles = Nat.card (Quotient G.circleSetoid) + G.numEmptyCircles := by
  rw [numCircles, numClassesUnder_eq_card_quotient G.next.injective Function.injective_id]

variable {G G'}

lemma circleSetoid_map (σ : Fin G.numArrows × Bool ≃ Fin G'.numArrows × Bool)
    (h : ∀ x, G'.next (σ x) = σ (G.next x)) {x y : Fin G.numArrows × Bool}
    (hxy : G.circleSetoid x y) : G'.circleSetoid (σ x) (σ y) := by
  induction hxy with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact .rel _ _ (Or.inl (h a))
    · exact .refl _
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Diagrams whose successor maps correspond under a bijection of the end points have as many
circles. -/
lemma numCircles_congr (σ : Fin G.numArrows × Bool ≃ Fin G'.numArrows × Bool)
    (h : ∀ x, G'.next (σ x) = σ (G.next x)) (he : G.numEmptyCircles = G'.numEmptyCircles) :
    G.numCircles = G'.numCircles := by
  have h' : ∀ x, G.next (σ.symm x) = σ.symm (G'.next x) := fun x =>
    σ.injective (by rw [Equiv.apply_symm_apply, ← h, Equiv.apply_symm_apply])
  rw [numCircles_eq_card_quotient, numCircles_eq_card_quotient, he,
    Nat.card_congr (Quotient.congr σ fun x y => ⟨circleSetoid_map σ h, fun hxy => by
      simpa using circleSetoid_map σ.symm h' hxy⟩)]

lemma IsIso.numCircles_eq (h : G.IsIso G') : G.numCircles = G'.numCircles := by
  obtain ⟨he, e, -, hn⟩ := h
  exact numCircles_congr (e.prodCongr (Equiv.refl Bool)) (fun x => hn x) he

lemma circleSetoid_iterate (G : GaussDiagram) (x : Fin G.numArrows × Bool) (n : ℕ) :
    G.circleSetoid x (G.next^[n] x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .trans _ _ _ ih (.rel _ _ (Or.inl (Function.iterate_succ_apply' _ _ _).symm))

/-- Two ends lie on one circle exactly when going forward from the first reaches the second. -/
lemma circleSetoid_iff {x y : Fin G.numArrows × Bool} :
    G.circleSetoid x y ↔ ∃ n : ℕ, G.next^[n] x = y := by
  refine ⟨fun h => ?_, fun ⟨n, h⟩ => h ▸ G.circleSetoid_iterate x n⟩
  have hper : ∀ z, G.next^[orderOf G.next] z = z := fun z => by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  | refl a => exact ⟨0, rfl⟩
  | symm a b _ ih =>
    obtain ⟨n, rfl⟩ := ih
    refine ⟨n * (orderOf G.next - 1), ?_⟩
    rw [← Function.iterate_add_apply]
    have h0 : 0 < orderOf G.next := orderOf_pos _
    rw [show n * (orderOf G.next - 1) + n = orderOf G.next * n by
      rw [mul_comm (orderOf G.next) n, ← Nat.mul_succ]; congr 1; omega]
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hper a) n
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨n, rfl⟩ := ih₁
    obtain ⟨m, rfl⟩ := ih₂
    exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩

end GaussDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

lemma visitOfSlot_opposite (x : Fin D.numCrossings × Fin 4) :
    D.visitOfSlot (D.opposite x) = D.visitOfSlot x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> rfl

lemma circleSetoid_visitOfSlot {x y : Fin D.numCrossings × Fin 4}
    (h : generatedSetoid D.edge D.opposite x y) :
    D.gaussDiagram.circleSetoid (D.visitOfSlot x) (D.visitOfSlot y) := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · cases ho : D.isOutgoing a
      · refine .symm _ _ (.rel _ _ (Or.inl ?_))
        have ha := D.eq_slot_of_isOutgoing a
        rw [ho, if_neg Bool.false_ne_true] at ha
        show (D.gaussDiagram.next (D.visitOfSlot (D.edge a))) = D.visitOfSlot a
        refine (Equiv.eq_symm_apply _).1 ?_
        show _ = D.visitOfSlot (D.edge ((D.visitOfSlot a).1,
          D.inSlot (D.visitOfSlot a).1 (D.visitOfSlot a).2))
        exact congrArg (fun z => D.visitOfSlot (D.edge z)) ha
      · refine .rel _ _ (Or.inl ?_)
        have ha := D.eq_slot_of_isOutgoing a
        rw [ho, if_pos rfl] at ha
        exact (congrArg (fun z => D.visitOfSlot (D.edge z)) ha).symm
    · exact D.visitOfSlot_opposite a ▸ .refl _
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma opposite_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.opposite (c, D.outSlot c b) = (c, D.inSlot c b) := by
  cases b <;> cases h : D.isPositive c <;>
    simp [UnorientedDiagram.opposite, outSlot, inSlot, h]

lemma generatedSetoid_outSlot {p q : Fin D.numCrossings × Bool}
    (h : D.gaussDiagram.circleSetoid p q) :
    generatedSetoid D.edge D.opposite (p.1, D.outSlot p.1 p.2) (q.1, D.outSlot q.1 q.2) := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · refine .trans _ (D.edge (a.1, D.outSlot a.1 a.2)) _ (.rel _ _ (Or.inl rfl))
        (.symm _ _ (.rel _ _ (Or.inr ?_)))
      exact (D.opposite_outSlot _ _).trans (D.edge_outSlot a.1 a.2).symm
    · exact .refl _
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma generatedSetoid_visit_self (x : Fin D.numCrossings × Fin 4) :
    generatedSetoid D.edge D.opposite x
      (x.1, D.outSlot x.1 (D.visitOfSlot x).2) := by
  have hx := D.eq_slot_of_isOutgoing x
  cases ho : D.isOutgoing x
  · rw [ho, if_neg Bool.false_ne_true] at hx
    refine .symm _ _ (.rel _ _ (Or.inr ?_))
    exact (D.opposite_outSlot _ _).trans hx.symm
  · rw [ho, if_pos rfl] at hx
    exact hx ▸ .refl _

/-- The components of a code are the circles of its Gauss diagram. -/
theorem numCircles_gaussDiagram : D.gaussDiagram.numCircles = D.numComponents := by
  rw [GaussDiagram.numCircles_eq_card_quotient, UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient D.edge.injective D.opposite_involutive.injective]
  congr 1
  refine Nat.card_congr ⟨Quotient.map' (fun p => (p.1, D.outSlot p.1 p.2))
    (fun _ _ h => D.generatedSetoid_outSlot h),
    Quotient.map' D.visitOfSlot (fun _ _ h => D.circleSetoid_visitOfSlot h), ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn' with
    | _ p => exact congrArg Quotient.mk'' (D.visitOfSlot_outSlot p.1 p.2)
  · intro q
    induction q using Quotient.inductionOn' with
    | _ x => exact (Quotient.sound' (D.generatedSetoid_visit_self x)).symm

end LinkDiagram

end Canon

import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# Turning tangles over

Turning over a four-ended tangle twice gives it back, and keeps it planar.
-/

open Function

namespace Canon.UnorientedVirtualTangleDiagram

/-- A planar tangle stays planar when it is turned over. -/
theorem IsPlanar.turnOver {T : UnorientedVirtualTangleDiagram 4} (h : T.IsPlanar) :
    T.turnOver.IsPlanar := by
  set φ : (Fin T.numCrossings × Fin 4) ⊕ Fin 4 ≃ (Fin T.numCrossings × Fin 4) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm
  have hedge : ∀ x, φ (T.turnOver.edge x) = T.edge (φ x) := fun x => φ.apply_symm_apply _
  have hturn : ∀ x, T.turn (φ (T.turnOver.turn x)) = φ x := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg Sum.inl
        (Prod.ext rfl ((by decide : ∀ s : Fin 4, 1 - (s + 1) + 1 = 1 - s) s))
    · exact congrArg Sum.inr (by revert i; decide)
  let t : Equiv.Perm ((Fin T.numCrossings × Fin 4) ⊕ Fin 4) :=
    Equiv.ofBijective T.turn (Finite.injective_iff_bijective.1 T.turn_injective)
  have hturn' : ∀ x, φ (T.turnOver.turn x) = t.symm (φ x) := fun x =>
    t.eq_symm_apply.2 (hturn x)
  have e₁ : T.turnOver.numFaces = numClassesUnder (fun x => t.symm (T.edge x)) id :=
    numClassesUnder_congr φ (fun x => (hturn' _).trans (congrArg t.symm (hedge x))) fun _ => rfl
  have e₂ : numClassesUnder T.turnOver.edge T.turnOver.turn = numClassesUnder T.edge t.symm :=
    numClassesUnder_congr φ hedge hturn'
  have h1 : numClassesUnder (fun x => t.symm (T.edge x)) id =
      numClassesUnder (fun x => T.turn (T.edge x)) id := by
    show _ = numClassesUnder (T.turn ∘ T.edge) id
    rw [numClassesUnder_congr T.edge (g := id) (f' := T.edge ∘ t.symm) (g' := id)
        (fun _ => rfl) (fun _ => rfl),
      numClassesUnder_eq_card_quotient (T.edge.injective.comp t.symm.injective) injective_id,
      numClassesUnder_eq_card_quotient (T.turn_injective.comp T.edge.injective) injective_id]
    refine congrArg (fun s => Nat.card (Quotient s)) ?_
    ext a b
    constructor <;> intro r <;> induction r with
    | rel a b r =>
      rcases r with rfl | rfl
      · refine .symm _ _ (.rel _ _ (.inl ?_))
        first
          | exact (congrArg T.turn (T.edge_edge _)).trans (t.apply_symm_apply a)
          | exact (congrArg T.edge (t.symm_apply_apply _)).trans (T.edge_edge a)
      · exact .refl _
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  have h2 : numClassesUnder T.edge t.symm = numClassesUnder T.edge T.turn := by
    rw [numClassesUnder_eq_card_quotient T.edge.injective t.symm.injective,
      numClassesUnder_eq_card_quotient T.edge.injective T.turn_injective]
    refine congrArg (fun s => Nat.card (Quotient s)) ?_
    ext a b
    constructor <;> intro r <;> induction r with
    | rel a b r =>
      rcases r with rfl | rfl
      · exact .rel _ _ (.inl rfl)
      · refine .symm _ _ (.rel _ _ (.inr ?_))
        first
          | exact t.apply_symm_apply a
          | exact t.symm_apply_apply a
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  unfold IsPlanar at *
  rw [e₁, e₂, h1, h2]
  exact h

/-- Turning over twice gives the tangle back. -/
theorem turnOver_turnOver (T : UnorientedVirtualTangleDiagram 4) : T.turnOver.turnOver = T := by
  obtain ⟨n, f, e, h₁, h₂⟩ := T
  simp only [turnOver, UnorientedVirtualTangleDiagram.mk.injEq, heq_eq_eq, true_and]
  refine Equiv.ext fun x => ?_
  simp only [Equiv.trans_apply]
  set σ : (Fin n × Fin 4) ⊕ Fin 4 ≃ (Fin n × Fin 4) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm
  have hσ : ∀ y, σ (σ y) = y := by
    rintro (⟨c, s⟩ | i) <;> simp [σ]
  have hσ' : ∀ y, σ.symm y = σ y := fun y => σ.symm_apply_eq.2 (hσ y).symm
  simp only [hσ', hσ]

end Canon.UnorientedVirtualTangleDiagram

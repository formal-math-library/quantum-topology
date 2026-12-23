import Canon.Other.Proofs.Lemmas.Knot.Tangle.StackedCode

/-!
# States of a tangle code smoothed at one crossing

A code is the smoothing of another at a crossing when it has the other crossings and each of its
edges runs through edges of the other, turning at that crossing as the smoothing does. Its states
then are those of the other with that smoothing at the crossing: they join the same ends and have
the same circles.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b)

/-- The slot joined to a slot by the `B`-smoothing (`β = true`) or by the `A`-smoothing. -/
def smoothSlot (β : Bool) (s : Fin 4) : Fin 4 :=
  if β then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s

theorem smoothSlot_involutive (β : Bool) : Function.Involutive (smoothSlot β) := by
  cases β <;> intro s <;> fin_cases s <;> rfl

/-- Across the smoothed crossing `c`; all other places stay put. -/
def slotWire (c : Fin D.numCrossings) (β : Bool) : D.Place → D.Place :=
  Sum.map (fun y => (y.1, if y.1 = c then smoothSlot β y.2 else y.2)) id

theorem slotWire_involutive (c : Fin D.numCrossings) (β : Bool) :
    Function.Involutive (D.slotWire c β) := by
  rintro (⟨c', s⟩ | i)
  · by_cases h : c' = c <;> simp [slotWire, h, smoothSlot_involutive β s]
  · rfl

variable {D} {G : UnorientedVirtualTangleDiagram b} {c : Fin D.numCrossings} {β : Bool}
  {e : {c' // c' ≠ c} ≃ Fin G.numCrossings}

/-- A place of the smoothed code, in the code before. -/
def smoothPlace (e : {c' // c' ≠ c} ≃ Fin G.numCrossings) : G.Place → D.Place :=
  Sum.map (fun y => ((e.symm y.1).1, y.2)) id

theorem smoothPlace_injective : Function.Injective (smoothPlace e) :=
  Sum.map_injective.2 ⟨fun _ _ h => Prod.ext (e.symm.injective (Subtype.ext (Prod.ext_iff.1 h).1))
    (Prod.ext_iff.1 h).2, Function.injective_id⟩

theorem slotWire_eq_self_iff (x : D.Place) :
    D.slotWire c β x = x ↔ x ∈ Set.range (smoothPlace e) := by
  constructor
  · rcases x with ⟨c', s⟩ | i <;> intro h
    · by_cases hc : c' = c
      · simp [slotWire, hc] at h
        exfalso
        revert h
        cases β <;> fin_cases s <;> decide
      · exact ⟨inl (e ⟨c', hc⟩, s), by simp [smoothPlace]⟩
    · exact ⟨inr i, rfl⟩
  · rintro ⟨⟨d, s⟩ | i, rfl⟩
    · simp [smoothPlace, slotWire, (e.symm d).2]
    · rfl

variable (D) in
/-- `G` is `D` with the crossing `c` smoothed, the other crossings numbered by `e`. -/
structure IsSmoothedAt (c : Fin D.numCrossings) (β : Bool) (G : UnorientedVirtualTangleDiagram b)
    (e : {c' // c' ≠ c} ≃ Fin G.numCrossings) : Prop where
  edge : ∀ x, generatedSetoid D.edge (D.slotWire c β) (smoothPlace e x) (smoothPlace e (G.edge x))
  numFreeCircles : G.numFreeCircles = D.numFreeCircles +
    Nat.card {q : Quotient (generatedSetoid D.edge (D.slotWire c β)) //
      ∀ x, D.slotWire c β x = x → q ≠ Quotient.mk _ x}

/-- The state before smoothing of a state of the smoothed code. -/
def smoothedState (e : {c' // c' ≠ c} ≃ Fin G.numCrossings) (β : Bool)
    (B : Finset (Fin G.numCrossings)) : Finset (Fin D.numCrossings) :=
  (if β then {c} else ∅) ∪ B.map (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem mem_smoothedState_self (B : Finset (Fin G.numCrossings)) :
    c ∈ smoothedState e β B ↔ β = true := by
  cases β <;> simp [smoothedState]
  intro x _
  exact (e.symm x).2

theorem mem_smoothedState (B : Finset (Fin G.numCrossings)) (d : Fin G.numCrossings) :
    (e.symm d).1 ∈ smoothedState e β B ↔ d ∈ B := by
  have h := (e.symm d).2
  cases β <;> simp [smoothedState, h, ← Subtype.ext_iff]

theorem smoothPartner_smoothPlace (B : Finset (Fin G.numCrossings)) (x : G.Place) :
    smoothPlace e (G.smoothPartner B x) =
      D.smoothPartner (smoothedState e β B) (smoothPlace e x) := by
  rcases x with ⟨d, s⟩ | i
  · simp [smoothPlace, smoothPartner, mem_smoothedState]
  · rfl

theorem isStopAt_slotWire (B : Finset (Fin G.numCrossings)) :
    IsStopAt (D.smoothPartner (smoothedState e β B)) (D.slotWire c β) (smoothPlace e) where
  kept y := (slotWire_eq_self_iff _).2 ⟨y, rfl⟩
  other x hx := by
    rcases x with ⟨c', s⟩ | i
    · obtain rfl : c' = c := by
        by_contra hc
        exact hx ⟨inl (e ⟨c', hc⟩, s), by simp [smoothPlace]⟩
      cases β <;> simp [slotWire, smoothPartner, mem_smoothedState_self, smoothSlot]
    · exact absurd ⟨inr i, rfl⟩ hx
  map_kept y := ⟨_, smoothPartner_smoothPlace B y⟩

namespace IsSmoothedAt

variable (H : IsSmoothedAt D c β G e)

include H

/-- A run along edges and the smoothed crossing from a place of the smoothed code ends at the other
end of its edge. -/
theorem eq_or_eq_edge (x y : G.Place)
    (h : generatedSetoid D.edge (D.slotWire c β) (smoothPlace e x) (smoothPlace e y)) :
    y = x ∨ y = G.edge x :=
  IsStopAt.eq_or_eq_of_run smoothPlace_injective D.edge_edge D.edge_ne
    (D.slotWire_involutive c β) slotWire_eq_self_iff H.edge G.edge_ne x y h

/-- Two places of a state of the smoothed code are joined exactly when they are so before. -/
theorem stateSetoid_iff (B : Finset (Fin G.numCrossings)) (x y : G.Place) :
    generatedSetoid G.edge (G.smoothPartner B) x y ↔
      generatedSetoid D.edge (D.smoothPartner (smoothedState e β B))
        (smoothPlace e x) (smoothPlace e y) :=
  ((isStopAt_slotWire B).rel_iff_of_exit H.edge H.eq_or_eq_edge
    (smoothPartner_smoothPlace B) x y).symm

/-- The circles of a state of the smoothed code are those of the state before. -/
theorem numClosed_add (B : Finset (Fin G.numCrossings)) :
    G.numClosed (G.smoothPartner B) + G.numFreeCircles =
      D.numClosed (D.smoothPartner (smoothedState e β B)) + D.numFreeCircles := by
  have h₁ := (isStopAt_slotWire B).card_quotient_eq_of_exit smoothPlace_injective H.edge
    H.eq_or_eq_edge (smoothPartner_smoothPlace B)
  have hlost : IsStopAt.numLost (isStopAt_slotWire (e := e) (β := β) B) D.edge =
      Nat.card {q : Quotient (generatedSetoid D.edge (D.slotWire c β)) //
        ∀ x, D.slotWire c β x = x → q ≠ Quotient.mk _ x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => ⟨fun h x hx => by
      obtain ⟨y, rfl⟩ := (slotWire_eq_self_iff (e := e) x).1 hx
      exact h y, fun h y => h _ ((slotWire_eq_self_iff _).2 ⟨y, rfl⟩)⟩)
  have h₂ := Setoid.card_quotient_eq_add_comap (generatedSetoid G.edge (G.smoothPartner B))
    fun i : Fin b => (inr i : G.Place)
  have h₃ := Setoid.card_quotient_eq_add_comap
    (generatedSetoid D.edge (D.smoothPartner (smoothedState e β B)))
    fun i : Fin b => (inr i : D.Place)
  have h₄ : Nat.card (Quotient ((generatedSetoid G.edge (G.smoothPartner B)).comap
      fun i : Fin b => (inr i : G.Place))) =
      Nat.card (Quotient ((generatedSetoid D.edge (D.smoothPartner (smoothedState e β B))).comap
        fun i : Fin b => (inr i : D.Place))) :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun i j =>
      H.stateSetoid_iff B (inr i) (inr j))
  have hfree := H.numFreeCircles
  show Nat.card {q : Quotient (generatedSetoid G.edge (G.smoothPartner B)) //
      ∀ i, q ≠ Quotient.mk _ (inr i)} + _ =
    Nat.card {q : Quotient (generatedSetoid D.edge (D.smoothPartner (smoothedState e β B))) //
      ∀ i, q ≠ Quotient.mk _ (inr i)} + _
  rw [hlost] at h₁
  omega

end IsSmoothedAt

end Canon.UnorientedVirtualTangleDiagram

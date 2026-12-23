/-
The components of the state graph with all crossings as edges.
-/
import Canon.Lemmas.StateCircles.Basic

/-!
# The state graph with every crossing as an edge

* `StateCircles.numComponentsB_univ`: its components are the connected components of the diagram.
-/

namespace StateCircles

variable {H C : Type*} {α a b : H → H} {cr : H → C}

/-- With every crossing as an edge, the components of the graph on the circles of `b` are the
connected components of the diagram. -/
theorem numComponentsB_univ [Fintype C] :
    numComponentsB α a b cr Finset.univ = Nat.card (Quotient (connSetoid α a b)) := by
  have hle : circleSetoid α b ≤ connSetoid α a b :=
    Setoid.eqvGen_mono fun _ _ h => h.imp id Or.inr
  let g : Quotient (circleSetoid α b) → Quotient (connSetoid α a b) :=
    Quotient.map' id fun _ _ h => hle h
  have hg : ∀ p q, graphSetoid α a b cr Finset.univ p q → g p = g q := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨d, -, rfl, rfl⟩ := h
      exact Quotient.sound' (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  have hconn : ∀ x y, connSetoid α a b x y →
      graphSetoid α a b cr Finset.univ (Quotient.mk'' x) (Quotient.mk'' y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl | rfl
      · rw [Quotient.sound' (circleSetoid_apply_left α b x)]
      · exact Relation.EqvGen.rel _ _ ⟨x, Finset.mem_univ _, rfl, rfl⟩
      · rw [Quotient.sound' (circleSetoid_apply_right α b x)]
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ ih
    | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'
  refine Nat.card_eq_of_bijective (Quotient.lift g hg) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn' with
    | h p =>
    induction q using Quotient.inductionOn' with
    | h q =>
    induction p using Quotient.inductionOn' with
    | h x =>
    induction q using Quotient.inductionOn' with
    | h y => exact fun h => Quotient.sound' (hconn x y (Quotient.exact' h))
  · intro p
    induction p using Quotient.inductionOn' with
    | h x => exact ⟨Quotient.mk'' (Quotient.mk'' x), rfl⟩

end StateCircles

/-
The curves of a state of a virtual tangle diagram, in both descriptions.
-/
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Published3.VirtualTangle.State

/-!
# The curves of a state

For a code `D` the relation `D.stateSetoid B` says which slots of the crossings and which ends lie
on one arc or circle of the state with the `1`-smoothing at the crossings in `B`.  Its classes and
the circles without crossings are the components of the complete resolution of this state.

## Main result

* `Published3.Links.VirtualTangleCode.componentEquiv`: the bijection with the official components.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan

/-- A bijection that respects two pairs of maps respects the relations that they generate. -/
theorem generatedSetoid_iff_circleSetoid {X Y : Type*} (e : X ≃ Y) {f g : X → X} {f' g' : Y → Y}
    (hf : ∀ x, f' (e x) = e (f x)) (hg : ∀ x, g' (e x) = e (g x)) (x y : X) :
    Canon.generatedSetoid f g x y ↔ StateCircles.circleSetoid f' g' (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y h =>
      rcases h with rfl | rfl
      exacts [.rel _ _ (.inl (hf x).symm), .rel _ _ (.inr (hg x).symm)]
  · suffices h : ∀ u v, StateCircles.circleSetoid f' g' u v →
        Canon.generatedSetoid f g (e.symm u) (e.symm v) by
      intro hxy
      simpa using h _ _ hxy
    intro u v h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel u v h =>
      obtain ⟨x, rfl⟩ := e.surjective u
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (by simp [hf]))
      · exact .rel _ _ (.inr (by simp [hg]))

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))

/-- A state smooths the crossings in the same way in both descriptions. -/
theorem stateSmooth_slotEquiv (x : D.Place) :
    (ofCode D).stateSmooth (fun c : Fin D.numCrossings => decide (c ∈ B)) (slotEquiv _ b x) =
      slotEquiv _ b (D.smoothPartner B x) := by
  rcases x with ⟨c, p⟩ | i
  · have hs : ∀ (a : Bool) (p : Fin 4), (crossingSmoothing true a).pair p =
        if a then ![3, 2, 1, 0] p else ![1, 0, 3, 2] p := by
      decide
    exact congrArg (fun q => slotEquiv D.numCrossings b (.inl (c, q)))
      ((hs _ p).trans (if_congr (decide_eq_true_iff (p := c ∈ B)) rfl rfl))
  · rfl

/-- **The curves of a state.** Two places of a code lie on one curve of a state exactly when the
ends of arcs there lie on one curve of this state of the diagram. -/
theorem stateSetoid_iff (x y : D.Place) :
    D.stateSetoid B x y ↔
      (ofCode D).sameComponent (fun c : Fin D.numCrossings => decide (c ∈ B)) (slotEquiv _ b x)
        (slotEquiv _ b y) :=
  generatedSetoid_iff_circleSetoid (slotEquiv D.numCrossings b) (pair_slotEquiv D)
    (stateSmooth_slotEquiv D B) x y

/-- **The components of a resolution** are the curves of the state of the code through its slots and
ends, and its circles without crossings. -/
def componentEquiv : Quotient (D.stateSetoid B) ⊕ Fin D.numFreeCircles ≃
    (ofCode D).StateComponent fun c : Fin D.numCrossings => decide (c ∈ B) :=
  Equiv.sumCongr (Quotient.congr (slotEquiv D.numCrossings b) (stateSetoid_iff D B)) (Equiv.refl _)

end Published3.Links.VirtualTangleCode

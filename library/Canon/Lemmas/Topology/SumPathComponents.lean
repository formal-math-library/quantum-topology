/-
The path components of a disjoint union.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected

/-!
# Path components of a disjoint union

* `not_joined_inl_inr`: no path joins the two summands of a disjoint union.
* `ZerothHomotopy.mk_inl_ne_mk_inr`: the two summands lie in different path components.
-/

open unitInterval

section Sum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- No path joins a point of the first summand of a disjoint union to a point of the second. -/
theorem not_joined_inl_inr (x : X) (y : Y) : ¬ Joined (Sum.inl x : X ⊕ Y) (Sum.inr y) := by
  rintro ⟨γ⟩
  have hcont : Continuous (Sum.elim (fun _ : X => true) (fun _ : Y => false)) :=
    Continuous.sumElim continuous_const continuous_const
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (hcont.comp γ.continuous) (x := 0) (y := 1)
  simp at h

/-- The two summands of a disjoint union lie in different path components. -/
theorem ZerothHomotopy.mk_inl_ne_mk_inr (x : X) (y : Y) :
    ZerothHomotopy.mk (Sum.inl x : X ⊕ Y) ≠ ZerothHomotopy.mk (Sum.inr y) := fun h =>
  not_joined_inl_inr x y (Quotient.exact h)

end Sum

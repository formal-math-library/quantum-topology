/-
Composites with rotations and with concentric curves.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Cap

/-!
# Composites with elementary annular diagrams

## Main results

* `AnnularTL.Diagram.comp_rotation`: composing with a rotation on the inside turns the inner circle.
* `AnnularTL.Diagram.rotation_comp_rotation`: rotations add.
* `AnnularTL.Diagram.comp_concentric`: composing with concentric curves adds to the closed curves.
* `AnnularTL.Diagram.rotation_looselyEquivalent`: rotations by numbers congruent modulo the number
  of points are loosely equivalent.
-/

namespace AnnularTL.Diagram

variable {n p : ℕ}

/-- Composing with a rotation on the inside turns the inner circle, and erases no circle. -/
theorem comp_rotation (D : Diagram n p) (a : ℤ) :
    D.comp (rotation n a) = D.shiftInner a ∧ D.circles (rotation n a) = 0 := by
  obtain ⟨hc, he⟩ := Gluing.circles_shiftInner D (Diagram.id n) a
  have h := congrArg Diagram.loops D.comp_id
  refine ⟨Diagram.ext (funext fun x => ?_) ?_, hc.trans D.circles_id_right⟩
  · show Gluing.arc D ((Diagram.id n).shiftInner a) x = _
    rw [Gluing.arc_shiftInner]
    exact congrArg (Boundary.shiftInner (-a))
      (congrFun (congrArg Diagram.arc D.comp_id) (x.shiftInner a))
  · show 0 + D.loops + Gluing.essentialCircles D ((Diagram.id n).shiftInner a) = D.loops
    rw [he]
    exact h

/-- Rotations add, and no circle is erased. -/
theorem rotation_comp_rotation (a b : ℤ) :
    (rotation n b).comp (rotation n a) = rotation n (b + a) ∧
      (rotation n b).circles (rotation n a) = 0 :=
  ⟨(comp_rotation _ a).1.trans (shiftInner_shiftInner b a _), (comp_rotation _ a).2⟩

/-- The rotation by nothing is the radial diagram. -/
theorem rotation_zero : rotation n 0 = Diagram.id n :=
  shiftInner_zero _

/-- Rotations that differ by whole turns are loosely equivalent. -/
theorem rotation_looselyEquivalent {a b : ℤ} (h : (n : ℤ) ∣ b - a) :
    (rotation n a).LooselyEquivalent (rotation n b) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, (shiftInner_shiftInner a (c * n) _).trans ?_⟩
  rw [rotation, show a + c * n = b by linarith]

/-- Composing a diagram from the empty circle with concentric curves adds them to its closed
curves, and erases no circle. -/
theorem comp_concentric (D : Diagram 0 p) (e : ℕ) :
    (D.comp (concentric e)).arc = D.arc ∧ (D.comp (concentric e)).loops = e + D.loops ∧
      D.circles (concentric e) = 0 := by
  refine ⟨funext fun x => ?_, rfl, rfl⟩
  rcases x with a | t
  · exact a.2.elim0
  · rcases ht : D.arc (Sum.inr t) with a | t'
    · exact a.2.elim0
    · simp [Diagram.comp, Gluing.arc, Gluing.walk, Gluing.start, ht]

/-- Concentric curves compose by adding. -/
theorem concentric_comp_concentric (a b : ℕ) :
    (concentric b).comp (concentric a) = concentric (a + b) ∧
      (concentric b).circles (concentric a) = 0 :=
  ⟨Diagram.ext (comp_concentric _ a).1 rfl, rfl⟩

/-- A composite with concentric curves is the diagram with that many more closed curves. -/
theorem comp_concentric_eq {D D' : Diagram 0 p} {e : ℕ} (ha : D'.arc = D.arc)
    (hl : D'.loops = e + D.loops) : D.comp (concentric e) = D' :=
  Diagram.ext ((comp_concentric D e).1.trans ha.symm) hl.symm

end AnnularTL.Diagram

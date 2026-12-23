import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Canon.Lemmas.RibbonGraph.Eval.Objects
import Canon.RibbonDiagram.Basic

/-!
# The object of a point of a ribbon diagram

A point with a colour and a direction contributes the object `RibbonGraphB.Boundary.ptObj`, the
colour or its right dual. This is the official object of the signed colour. The half-edges of a
coloured graph on the sphere contribute the colour or its left dual, which in a pivotal category is
isomorphic to the right dual, compatibly with the pairings.

## Main definitions and results

* `Published3.Links.PointObject.ptObj_eq`
* `Published3.Links.PointObject.ptObjIso`
* `Published3.Links.PointObject.coevaluation_dualIso`
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace Published3.Links.PointObject

open RibbonGraphB.Boundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of a point is the official object of its signed colour. -/
theorem ptObj_eq (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    ptObj a = RibbonDiagramB.signedObj (a.2.2.1, a.2.2.2) := by
  obtain ⟨x, f, X, _ | _⟩ := a <;> rfl

variable [LeftRigidCategory C] (p : ∀ X : C, X ≅ ᘁ(ᘁX : C))

/-- The right and the left dual of an object of a pivotal category. -/
def dualIso (X : C) : Xᘁ ≅ (ᘁX : C) :=
  rightDualIso HasRightDual.exact (exactPairingCongrLeft (p X))

/-- The isomorphism of the duals takes the coevaluation to that of the half-edges. -/
theorem coevaluation_dualIso (X : C) :
    η_ X Xᘁ ≫ X ◁ (dualIso p X).hom = SphericalGraph.legCup p X true := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ X X
    (@HasRightDual.mk C _ _ X (ᘁX : C) (exactPairingCongrLeft (p X))) inferInstance (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h
  exact h

/-- The object of a point is isomorphic to that of a half-edge with the same colour and
direction. -/
def ptObjIso : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
    ptObj a ≅ SphericalGraph.signedObj a.2.2.1 a.2.2.2
  | (_, _, X, true) => Iso.refl X
  | (_, _, X, false) => dualIso p X

end Published3.Links.PointObject

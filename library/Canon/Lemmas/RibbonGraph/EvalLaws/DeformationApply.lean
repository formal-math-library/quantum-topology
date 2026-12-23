/-
An invariant of ribbon diagrams that survives the erasure of a mark and is constant along smooth
families without annuli does not change under deformations through ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.EvalLaws.ShearedCut

/-!
# Invariance under deformations

A deformation through ribbon diagrams may slide the legs along the bases of the coupons, so the
families here are arbitrary smooth families. Let `ev` be a function of ribbon diagrams that
depends only on the figure, takes the same value on a diagram with a mark and on the diagram with
the mark erased, and is constant along the smooth families without annuli over open intervals, hence along all
families over open intervals. A family over `[0, 1]` extends to all times by a smooth step, so
`ev` takes the same value on diagrams deformable into each other.

* `RibbonGraphB.Diagram.IsDeformableTo.apply_eq_of_isErasure`: invariance under deformations.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

section Invariance

variable {X : Type*} (ev : Diagram A B → X)
  (hfree : ∀ (I : Set ℝ) (F : Family A B I), IsOpen I → I.OrdConnected →
    (∀ r, F.graph.annular r = false) →
      ∀ (t t' : ℝ) (ht : t ∈ I) (ht' : t' ∈ I), ev (F.diagram t ht) = ev (F.diagram t' ht'))
  (herase : ∀ (W Y : Diagram A B) (c : Fin W.graph.coupons) (x₀ x₁ : ℝ),
    W.IsErasure c x₀ x₁ Y → ev W = ev Y)
include hfree herase

/-- An invariant as above takes the same value on the two ends of a deformation step. -/
theorem IsDeformationStep.apply_eq_of_isErasure {E E' : Diagram A B}
    (h : E.IsDeformationStep E') : ev E = ev E' := by
  obtain ⟨F, rfl, rfl⟩ := h.exists_family
  exact F.apply_eq_of_isErasure ev hfree herase isOpen_univ ordConnected_univ _ _

/-- **Invariance under deformations, from the erasure of marks.** Let `ev` be a function of
ribbon diagrams with bottom `A` and top `B` that

* depends only on the figure of the diagram,
* is constant along every smooth family of diagrams without annuli over an open interval, and
* takes the same value on a diagram with a mark and on the diagram with that mark erased.

Then `ev` takes the same value on diagrams deformable into each other. -/
theorem IsDeformableTo.apply_eq_of_isErasure
    (hfig : ∀ D D' : Diagram A B, D.figure = D'.figure → ev D = ev D') {D D' : Diagram A B}
    (h : D.IsDeformableTo D') : ev D = ev D' := by
  induction h with
  | rel _ _ h =>
    exact h.elim (hfig _ _) (IsDeformationStep.apply_eq_of_isErasure ev hfree herase)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Invariance

end Diagram

end RibbonGraphB

end

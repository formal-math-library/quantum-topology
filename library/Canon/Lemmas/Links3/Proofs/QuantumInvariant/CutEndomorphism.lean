/-
The endomorphism of an object to which a ribbon graph with two ends is evaluated.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant

/-!
# The value of a ribbon graph with one end below and one above

`Canon.cutEndomorphism` evaluates a sliced diagram with one upward end coloured `V` at the bottom
and at the top to an endomorphism of `V`.  The official functor `RibbonDiagramB.eval` evaluates
expressions in elementary graphs.  Every expression has a class of sliced diagrams, with the same
value, and every such sliced diagram comes from an expression.

## Main results

* `Published3.Links.cutEndomorphism_eq_eval`: a sliced diagram and an expression of one class have
  the same value.
* `Published3.Links.exists_cutEndomorphism_eq_eval`: every sliced diagram has such an expression.
* `Published3.Links.exists_eval_eq_cutEndomorphism`: every expression has such a sliced diagram.
-/

universe v u

open CategoryTheory MonoidalCategory
open RibbonDiagramB.OtherBridge (line sliced)
open Canon.SlicedTangle.DiagramCategory (homMk)

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {V : C}

/-- The endomorphism of `V` given by a sliced diagram is the official value of every expression
with the same class of sliced diagrams. -/
theorem cutEndomorphism_eq_eval
    {T : Canon.SlicedTangle C (Canon.CouponColour C) [(V, true)] [(V, true)]}
    {E : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    (h : homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T = sliced E) :
    Canon.cutEndomorphism T = RibbonDiagramB.eval (TensorCat.otherTwist C) E := by
  have e := RibbonDiagramB.OtherBridge.evaluation_map_sliced (TensorCat.otherTwist C)
    (fun _ => rfl) E
  rw [← h] at e
  have e' : T.eval (id : C → C) (fun _ _ f => f) ≫ (ρ_ V).hom ≫ 𝟙 V =
      ((ρ_ V).hom ≫ 𝟙 V) ≫ RibbonDiagramB.eval (TensorCat.otherTwist C) E := e
  exact (RibbonDiagramB.OtherBridge.eq_inv_comp_comp_hom (ρ_ V) e').symm

/-- Every sliced diagram with one upward end coloured `V` at the bottom and at the top is the class
of an expression, whose official value is the endomorphism of `V` given by the diagram. -/
theorem exists_cutEndomorphism_eq_eval
    (T : Canon.SlicedTangle C (Canon.CouponColour C) [(V, true)] [(V, true)]) :
    ∃ E : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)),
      homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T = sliced E ∧
        Canon.cutEndomorphism T = RibbonDiagramB.eval (TensorCat.otherTwist C) E := by
  obtain ⟨E, hE⟩ := SharedLemmasB.exists_sliced_eq T
  exact ⟨E, hE, cutEndomorphism_eq_eval hE⟩

/-- Every expression with one upward end coloured `V` at the bottom and at the top has a sliced
diagram in its class, and the endomorphism of `V` given by it is the official value. -/
theorem exists_eval_eq_cutEndomorphism
    (E : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))) :
    ∃ T : Canon.SlicedTangle C (Canon.CouponColour C) [(V, true)] [(V, true)],
      homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T = sliced E ∧
        RibbonDiagramB.eval (TensorCat.otherTwist C) E = Canon.cutEndomorphism T := by
  obtain ⟨T, hT⟩ : ∃ T : Canon.SlicedTangle C (Canon.CouponColour C) [(V, true)] [(V, true)],
      homMk (X := line (.of (V, true))) (Y := line (.of (V, true))) T = sliced E :=
    Quotient.exists_rep (sliced E)
  exact ⟨T, hT, (cutEndomorphism_eq_eval hT).symm⟩

end Published3.Links

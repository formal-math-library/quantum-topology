/-
The two evaluations of link diagrams labelled by colours agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.Evaluation
import Canon.Published3.Tangle.ColourEvaluation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.WeightedSum

/-!
# Link diagrams labelled by colours

The components of a link diagram are labelled by colours, formal linear combinations of simple
objects.  The weighted sum of the diagram in the calculus of handles is the official value, read as
a scalar.

## Main results

* `Published3.Links.DiagramColours.weightedSum_smul_id`: the value of a diagram.
-/

universe w v u

open CategoryTheory MonoidalCategory
open Canon.SlicedTangle (NoCoupon noCouponMap)

namespace Published3.Links.DiagramColours

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (Canon.SimpleClass C)]

/-- **The value of a diagram labelled by colours.**  With the colour `∑ s, W i s • s` on the label
`i`, the official value of a link diagram is its weighted sum times the identity of the unit
object. -/
theorem weightedSum_smul_id {m : ℕ} (W : Fin m → Canon.SimpleClass C → k)
    (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) :
    HandleCalculus.weightedSum W d • 𝟙 (𝟙_ C) =
      (slicedTangleEquiv d).colourEvaluation (TensorCat.otherTwist C)
        (fun s : Canon.SimpleClass C => s.rep) W := by
  classical
  rw [HandleCalculus.weightedSum, SlicedTangle.colourEvaluation, Finset.sum_smul]
  refine Finset.sum_congr (Finset.ext fun f => by simp) fun f _ => ?_
  rw [mul_smul]
  refine congrArg _ ((Canon.endScalar_smul_id _).trans ?_)
  refine (Evaluation.eval_eq _ _ d).trans ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact congrArg (fun G => (slicedTangleEquiv d).evaluation _ _ G) (Subsingleton.elim _ _)

end Published3.Links.DiagramColours

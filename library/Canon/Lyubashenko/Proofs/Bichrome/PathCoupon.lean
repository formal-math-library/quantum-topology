/-
The value of a single coupon.
-/
import Canon.Bridge.Proofs.CGP.SlicedExpression
import Canon.Lyubashenko.Proofs.Contraction.Slices

/-!
# The value of a single coupon
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A coupon alone has its value. -/
theorem evalPath_coupon {s t : List (TangleEnd C)} (f : Box C s t)
    (h : IsPath s [(⟨[], .coupon f, []⟩ : Sl C)] t) :
    evalPath id boxMap _ h = f :=
  (evalPath_heq_eq id boxMap
    (show [(⟨[], .coupon f, []⟩ : Sl C)] = (SlicedTangle.couponDiagram f).slices by
      simp [ofGenerator]) h).trans (SlicedTangle.eval_couponDiagram id boxMap f)

end Lyubashenko.Bichrome

end

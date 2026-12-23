/-
The skein category of the plane is the category of colours, given that the values of diagrams
respect the cube relations.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponValue
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.Pushdown.Reduction
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PlaneEquivalence

/-!
# Colours as the skein category of the plane

The value of ribbon diagrams gives a drawn coupon its colour, and every diagram between points is
a drawing in the skein category. So only one property of the value is needed for points and
coupons to identify the colours with the skein category of the plane: it annihilates the cube
relations.

## Main statements

* `RibbonGraphB.SkeinCat.isEquivalence_pointCoupon_of_sound`: the equivalence, from soundness.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace

universe w v u

noncomputable section

namespace RibbonGraphB.SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Colours are the skein category of the plane** if the value of ribbon diagrams annihilates
the cube relations. -/
theorem isEquivalence_pointCoupon_of_sound (hθ : TensorCat.IsRibbon θ)
    (hsound : ∀ {n : ℕ} (c : Fin n → k) {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
      (T : Fin n → Diagram A B),
      SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).toSurface) →
        ∑ i, c i • (T i).presentedVal hθ hA hB = 0) :
    (pointCoupon k θ hθ).IsEquivalence :=
  isEquivalence_pointCoupon k hθ (isCentredEvaluation_presentedVal hθ) hsound
    (fun V W f => RibbonDiagramB.hasValue_coupon (X := FreeMonoidalCategory.of (V, true))
      (Y := FreeMonoidalCategory.of (W, true)) f hθ) fun V W T =>
      exists_drawn_homMk_eq k (U := (⊤ : Opens (ℝ × ℝ))) hθ (fun _ _ => trivial) le_top
        (X := FreeMonoidalCategory.of (V, true)) (Y := FreeMonoidalCategory.of (W, true)) T

end RibbonGraphB.SkeinCat

end

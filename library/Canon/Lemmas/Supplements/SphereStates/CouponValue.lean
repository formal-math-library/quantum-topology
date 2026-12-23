/-
Values of bordisms that say whether all coupons have the number one.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.Walls.CouponsInSphere
import Canon.Lemmas.Supplements.CollarDrawings.Frames

/-!
# Values that count coupons

Every morphism has a number, `0` or `1`, and the value of a bordism with a ribbon graph is the
product of the numbers on the coupons.

* `Supplements.couponValue n M`: this value of `M`, as a linear map.
* `Supplements.BallModel.isOne_filling_iff`, `Supplements.BallModel.isOne_cylinder_iff`: the
  coupons in a solid ball and in a cylinder are those of the drawings.
-/

universe v u

open BordismB CategoryTheory DefectTQFT DGGPR MonoidalCategory RibbonGraphB
open FurtherTheorems.GeneralisedOrbifolds

noncomputable section

namespace Supplements

section Value

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  (n : Arrow C → ZMod 2) {S T : DecoratedSurface C}

open Classical in
/-- The value of a bordism with a ribbon graph: `1` if all coupons have the number `1`, else `0`. -/
def couponValue (M : DecoratedCobordism S T) :
    𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2)) :=
  if IsOne n M.graph.figure then 𝟙 _ else 0

variable {n}

theorem couponValue_apply {M : DecoratedCobordism S T} (h : IsOne n M.graph.figure) (v : ZMod 2) :
    (couponValue n M).hom v = v :=
  congrArg (fun φ : 𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2)) => φ.hom v)
    (if_pos h)

theorem couponValue_apply_of_not {M : DecoratedCobordism S T} (h : ¬ IsOne n M.graph.figure)
    (v : ZMod 2) : (couponValue n M).hom v = (0 : ZMod 2) :=
  congrArg (fun φ : 𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 2)) => φ.hom v)
    (if_neg h)

open Classical in
/-- The vector of a filling is the product of the numbers. -/
theorem fillingVector_couponValue (M : DecoratedCobordism DecoratedSurface.empty S) :
    fillingVector (couponValue n) (Iso.refl _) M =
      if IsOne n M.graph.figure then (1 : ZMod 2) else 0 := by
  split_ifs with h
  exacts [couponValue_apply h 1, couponValue_apply_of_not h 1]

end Value

/-- The coupons that are drawn are those of the expression. -/
theorem forall_figure_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {n : Arrow C → ZMod 2} {x y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C x y) :
    (∀ w ∈ D.figure.2, n w.2 = 1) ↔ ∀ a ∈ D.couponArrows, n a = 1 := by
  rw [← RibbonDiagramB.arrows_figure]
  exact ⟨fun h _ ⟨w, hw, e⟩ => e ▸ h w hw, fun h w hw => h _ ⟨w, hw, rfl⟩⟩

/-- The coupon `f` alone has the number `1` exactly if `f` has. -/
theorem couponArrows_coupon {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : Arrow C → ZMod 2}
    (hn : ∀ a b : Arrow C, Nonempty (a ≅ b) → n a = n b) {X Y : C} (f : X ⟶ Y) :
    (∀ a ∈ (RibbonDiagramB.coupon (.of (X, true)) (.of (Y, true)) f).couponArrows, n a = 1) ↔
      n (Arrow.mk f) = 1 := by
  simp only [RibbonDiagramB.couponArrows, Set.mem_singleton_iff, forall_eq]
  exact iff_of_eq (congrArg (· = 1) (number_coupon hn (S := .of (X, true)) (T := .of (Y, true)) f))

namespace BallModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (n : Arrow C → ZMod 2) (B : BallModel) {X Y : C}

/-- The coupons in the solid ball are those of the two drawings. -/
theorem isOne_filling_iff (D : RibbonDiagramB C (.of (X, true)) (.of (Y, true)))
    (N : RibbonDiagramB C (row X Y) (row X Y)) : IsOne n (B.filling D N).graph.figure ↔
      (∀ a ∈ D.couponArrows, n a = 1) ∧ ∀ a ∈ N.couponArrows, n a = 1 := by
  have h : (drawing (beside (.cup X) D N)).figure.arrows = D.couponArrows ∪ N.couponArrows := by
    rw [figure_drawing, RibbonDiagramB.arrows_figure]
    simp [beside, RibbonDiagramB.couponArrows]
  refine (iff_of_eq (congrArg (IsOne n) (PlaneDisc.figure_collarGraph _ _ _ one_pos _))).trans
    ((isOne_image_iff _ _).trans ?_)
  change (∀ a ∈ (drawing (beside (.cup X) D N)).figure.arrows, n a = 1) ↔ _
  rw [h]
  simp only [Set.mem_union, or_imp, forall_and]

/-- The coupons in the cylinder are those of the drawing. -/
theorem isOne_cylinder_iff (U : RibbonDiagramB C (row X Y) (row X Y)) :
    IsOne n (B.cylinder U).graph.figure ↔ ∀ a ∈ U.couponArrows, n a = 1 := by
  have h : (drawing (U.comp (.id _))).figure.arrows = U.couponArrows := by
    rw [figure_drawing, RibbonDiagramB.arrows_figure]
    simp [RibbonDiagramB.couponArrows]
  refine (iff_of_eq (congrArg (IsOne n) (PlaneDisc.figure_cylinderGraph _ _
    exists_isCylinderReparam.choose_spec _))).trans
    ((isOne_image_iff _ _).trans ?_)
  change (∀ a ∈ (drawing (U.comp (.id _))).figure.arrows, n a = 1) ↔ _
  rw [h]

end BallModel

namespace BallModel

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {n : Arrow C → ZMod 2} (B : BallModel) {X Y : C}

/-- The vector of the solid ball with a drawing whose coupons are all of number `1` exactly if `f`
is. -/
theorem fillingVector_filling {D : RibbonDiagramB C (.of (X, true)) (.of (Y, true))} {f : X ⟶ Y}
    (h : (∀ a ∈ D.couponArrows, n a = 1) ↔ n (Arrow.mk f) = 1) :
    fillingVector (couponValue n) (Iso.refl _) (B.filling D (.id _)) = n (Arrow.mk f) := by
  rw [fillingVector_couponValue, B.isOne_filling_iff, h]
  simp only [RibbonDiagramB.couponArrows, Set.mem_empty_iff_false, false_imp_iff, implies_true,
    and_true]
  exact (show ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x by decide) _

/-- The vector of the solid ball with the coupon `f` is the number of `f`. -/
theorem fillingVector_filling_coupon (hn : ∀ a b : Arrow C, Nonempty (a ≅ b) → n a = n b)
    (f : X ⟶ Y) : fillingVector (couponValue n) (Iso.refl _) (B.filling
      (.coupon (.of (X, true)) (.of (Y, true)) f) (.id _)) = n (Arrow.mk f) :=
  B.fillingVector_filling (couponArrows_coupon hn f)

/-- The cylinder without a drawing acts as the identity. -/
theorem couponValue_cylinder_id (v : ZMod 2) :
    (couponValue n (B.cylinder (.id (row X Y)))).hom v = v :=
  couponValue_apply ((B.isOne_cylinder_iff n (.id (row X Y))).2 fun _ h => h.elim) v

end BallModel

end Supplements

end

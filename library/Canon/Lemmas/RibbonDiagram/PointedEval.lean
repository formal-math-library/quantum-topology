import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# The evaluation of diagrams in a pointed category over the field with two elements

In the pointed category `TensorCat.Pointed b` of a bicharacter with values in `ℤ/2` every
morphism is a scalar `0` or `1`, and every isomorphism is the scalar `1`: the braiding, every
twist and every rebracketing.  The Reshetikhin–Turaev evaluation of a diagram is therefore the
product of the scalars of its coupons: it is `1` when every coupon is coloured by the scalar
`1`, and `0` otherwise.

* `RibbonDiagramB.scalar_eval_eq_one_iff`: the evaluation of a diagram is the scalar `1`
  exactly when all the morphisms that colour the squares of its figure are.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

namespace RibbonDiagramB

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}

/-- A product in `ℤ/2` is `1` exactly when both factors are. -/
theorem zmodTwo_mul_eq_one_iff (x y : ZMod 2) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  revert x y
  decide

/-- Over `ℤ/2` an isomorphism of the pointed category is the scalar `1`. -/
theorem scalar_eq_one_of_isIso {x y : Pointed b} (f : x ⟶ y) [IsIso f] : scalar f = 1 := by
  have h : scalar f * scalar (inv f) = 1 := by
    rw [← scalar_comp, IsIso.hom_inv_id, scalar_id]
  exact ((zmodTwo_mul_eq_one_iff _ _).mp h).1

/-- Over `ℤ/2` the morphism that colours the square of a coupon has the scalar of the colour
of the coupon. -/
theorem scalar_rowIso_comp (X Y : FreeMonoidalCategory (Pointed b × Bool))
    (f : obj X ⟶ obj Y) : scalar ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) = scalar f := by
  rw [scalar_comp, scalar_comp, scalar_eq_one_of_isIso (rowIso X).hom,
    scalar_eq_one_of_isIso (rowIso Y).inv, one_mul, mul_one]

/-- Over `ℤ/2`, for every automorphism `θ` of the identity functor, the evaluation of a diagram
in the pointed category is the scalar `1` exactly when every morphism that colours a square of
its figure is the scalar `1`. -/
theorem scalar_eval_eq_one_iff (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) :
    ∀ {X Y : FreeMonoidalCategory (Pointed b × Bool)} (T : RibbonDiagramB (Pointed b) X Y),
      scalar (eval θ T) = 1 ↔ ∀ a ∈ couponArrows T, scalar a.hom = 1
  | _, _, RibbonDiagramB.comp f g => by
    have h : scalar (eval θ (f.comp g)) = scalar (eval θ f) * scalar (eval θ g) := rfl
    rw [h, zmodTwo_mul_eq_one_iff, scalar_eval_eq_one_iff θ f, scalar_eval_eq_one_iff θ g,
      couponArrows]
    simp only [Set.mem_union, or_imp, forall_and]
  | _, _, RibbonDiagramB.tensor f g => by
    have h : scalar (eval θ (f.tensor g)) = scalar (eval θ f) * scalar (eval θ g) := rfl
    rw [h, zmodTwo_mul_eq_one_iff, scalar_eval_eq_one_iff θ f, scalar_eval_eq_one_iff θ g,
      couponArrows]
    simp only [Set.mem_union, or_imp, forall_and]
  | X, Y, RibbonDiagramB.coupon _ _ f => by
    have h : eval θ (RibbonDiagramB.coupon X Y f) = f := rfl
    rw [h, couponArrows]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact (scalar_rowIso_comp X Y f).symm ▸ Iff.rfl
  | _, _, RibbonDiagramB.id X => by
    have h : scalar (eval θ (RibbonDiagramB.id X)) = 1 := rfl
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.struct s => by
    have h : scalar (eval θ (RibbonDiagramB.struct s)) = 1 :=
      haveI : IsIso s := IsIso.of_groupoid s
      scalar_eq_one_of_isIso ((FreeMonoidalCategory.project signedObj).map s)
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.crossing X Y => by
    have h : scalar (eval θ (RibbonDiagramB.crossing X Y)) = 1 :=
      scalar_eq_one_of_isIso (β_ (obj X) (obj Y)).hom
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.crossingInv X Y => by
    have h : scalar (eval θ (RibbonDiagramB.crossingInv X Y)) = 1 :=
      scalar_eq_one_of_isIso (β_ (obj X) (obj Y)).inv
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.twist X => by
    have h : scalar (eval θ (RibbonDiagramB.twist X)) = 1 :=
      scalar_eq_one_of_isIso (θ.hom.app (obj X))
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.twistInv X => by
    have h : scalar (eval θ (RibbonDiagramB.twistInv X)) = 1 :=
      scalar_eq_one_of_isIso (θ.inv.app (obj X))
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.cup V => by
    have h : scalar (eval θ (RibbonDiagramB.cup V)) = 1 := rfl
    simp [h, couponArrows]
  | _, _, RibbonDiagramB.cap V => by
    have h : scalar (eval θ (RibbonDiagramB.cap V)) = 1 := rfl
    simp [h, couponArrows]

end RibbonDiagramB

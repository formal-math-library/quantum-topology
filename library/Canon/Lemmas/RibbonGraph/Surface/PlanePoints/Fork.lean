/-
Two points beside each other in the plane fuse to one.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PairSpread
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Two points and no point in the plane

Two coloured points at the centres of the two planes of a pair are naturally isomorphic to one
point of the tensor product of their colours: the planes move to the two halves of the square,
where the coupon of the identity joins the two points. No point is isomorphic to one point of the
unit colour.

## Main definitions

* `RibbonGraphB.SkeinCat.forkPlane`: two points fuse.
* `RibbonGraphB.SkeinCat.unitPlane`: no point is a point of the unit colour.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)

/-- The row of the outgoing point of a colour. -/
abbrev pointRow (a : C) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.of (a, true)

/-- **Two points at the planes of a pair fuse to one.** -/
def forkPlane : pointsOf k θ hθ pairwiseDisjoint_pairPlane (fun _ => le_top) ≅
    (Pi.eval (fun _ : Fin 2 => C) 0).prod' (Pi.eval _ 1) ⋙ MonoidalCategory.tensor C ⋙
      pointCoupon k θ hθ :=
  NatIso.ofComponents
    (fun X => pairRows k θ (fun i => pointRow (X i)) ≪≫
      couponIso k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top ((pointRow (X
          0)).tensor (pointRow (X 1))))
    fun {X Y} f => by
      let D : ∀ i, RibbonDiagramB C (pointRow (X i)) (pointRow (Y i)) := fun i =>
        .coupon (pointRow (X i)) (pointRow (Y i)) (f i)
      let m : ∀ Z : Fin 2 → C, RibbonDiagramB C ((pointRow (Z 0)).tensor (pointRow (Z 1)))
          (pointRow (Z 0 ⊗ Z 1)) := fun Z =>
        .coupon ((pointRow (Z 0)).tensor (pointRow (Z 1))) (pointRow (Z 0 ⊗ Z 1))
          (𝟙 (Z 0 ⊗ Z 1))
      show (pairJuxtapose k θ).map (fun i => drawn k θ (D i) :
          (fun i => rowObj k θ (pointRow (X i))) ⟶ fun i => rowObj k θ (pointRow (Y i))) ≫
          (pairRows k θ fun i => pointRow (Y i)).hom ≫ drawn k θ (m Y) =
        ((pairRows k θ fun i => pointRow (X i)).hom ≫ drawn k θ (m X)) ≫
          drawn k θ (.coupon (pointRow (X 0 ⊗ X 1)) (pointRow (Y 0 ⊗ Y 1)) (f 0 ⊗ₘ f 1))
      rw [← Category.assoc, pairJuxtapose_map_comp_pairRows, Category.assoc, Category.assoc,
        drawn_comp, drawn_comp]
      refine congrArg (CategoryStruct.comp _) (drawn_congr k θ hθ ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The two points and then the coupon of the identity. -/
theorem forkPlane_hom_app (X : Fin 2 → C) :
    (forkPlane k θ hθ).hom.app X = (pairRows k θ fun i => pointRow (X i)).hom ≫
      drawn k θ (.coupon ((pointRow (X 0)).tensor (pointRow (X 1))) (pointRow (X 0 ⊗ X 1))
        (𝟙 (X 0 ⊗ X 1))) :=
  rfl

variable {φ : Fin 0 → PlaneEmbedding (ℝ × ℝ)} (hφ : PlaneEmbedding.PairwiseDisjoint φ)

theorem pointsOf_empty_obj (X : Fin 0 → C) :
    (pointsOf k θ hθ hφ (fun _ => le_top)).obj X =
      rowObj k θ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :=
  congrArg (obj k θ) (SurfaceBoundary.ext_pts ((pts_pointsOf_obj k θ hθ hφ (fun _ => le_top)
      X).trans
    ((range_eq_empty _).trans (image_empty _).symm)))

/-- **No point is a point of the unit colour.** -/
def unitPlane : pointsOf k θ hθ hφ (fun _ => le_top) ≅
    (Functor.const (Fin 0 → C)).obj ((pointCoupon k θ hθ).obj (𝟙_ C)) :=
  NatIso.ofComponents
    (fun X => eqToIso (pointsOf_empty_obj k θ hθ hφ X) ≪≫
      couponIso k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top
          FreeMonoidalCategory.unit)
    fun {X Y} f => by
      obtain rfl : X = Y := funext fun i => i.elim0
      obtain rfl : f = 𝟙 X := funext fun i => i.elim0
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id _).symm

/-- No point, then the coupon of the identity of the unit colour. -/
theorem unitPlane_hom_app (X : Fin 0 → C) :
    (unitPlane k θ hθ hφ).hom.app X = eqToHom (pointsOf_empty_obj k θ hθ hφ X) ≫
      drawn k θ (.coupon FreeMonoidalCategory.unit (pointRow (𝟙_ C)) (𝟙 (𝟙_ C))) :=
  rfl

end SkeinCat

end RibbonGraphB

end

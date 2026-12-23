import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.ActionPresheaf
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleFunctors
import Mathlib.Algebra.Category.MonCat.Basic

/-!
# The simplicial monoid of a weak product

The nerve of the category of functors that products pass through is a simplicial monoid, on which
`Bℤ/2` acts by homomorphisms.

## Main definitions

* `StatementNotions.WeakProduct.monoid`: this simplicial monoid with its action.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion FurtherProofs

open scoped CategoryTheory.Prod

namespace StatementNotions.WeakProduct

variable {C : Type u} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

theorem ModuleFunctor.hom_heq {P : WeakProduct θ} {F G F' G' : P.ModuleFunctor} (hF : F = F')
    (hG : G = G') {α : F ⟶ G} {β : F' ⟶ G'} (h : ∀ X, α.nat.app X ≍ β.nat.app X) : α ≍ β := by
  subst hF hG
  exact heq_of_eq (ModuleFunctor.hom_ext fun X => eq_of_heq (h X))

/-- The simplices of the nerve, with the product of functors. -/
abbrev Simplex (n : SimplexCategoryᵒᵖ) : Type u :=
  (nerve P.ModuleFunctor).obj n

instance (n : SimplexCategoryᵒᵖ) : Monoid (P.Simplex n) where
  one := (Functor.const _).obj 1
  mul F G := Functor.prod' F G ⋙ P.mulFunctor
  one_mul F := CategoryTheory.Functor.hext (fun i => one_mul (F.obj i)) fun i j f =>
    ModuleFunctor.hom_heq (one_mul _) (one_mul _) fun X => heq_of_eq
      ((congrArg (_ ≫ ·) ((F.obj j).functor.map_id X)).trans (Category.comp_id _))
  mul_one F := CategoryTheory.Functor.hext (fun i => mul_one (F.obj i)) fun i j f =>
    ModuleFunctor.hom_heq (mul_one _) (mul_one _) fun X => heq_of_eq (Category.id_comp _)
  mul_assoc F G H := CategoryTheory.Functor.hext (fun i => mul_assoc (F.obj i) _ _) fun i j f =>
    ModuleFunctor.hom_heq (mul_assoc _ _ _) (mul_assoc _ _ _) fun X => heq_of_eq
      ((congrArg (_ ≫ ·) ((H.obj j).functor.map_comp _ _)).trans (Category.assoc _ _ _).symm)

theorem involution_pow_mul (z : Parity.{u}) (F G : P.ModuleFunctor) :
    P.mulFunctor.map (P.involution.pow z F ×ₘ P.involution.pow z G) =
      P.involution.pow z (F * G) := by
  unfold IdInvolution.pow
  split
  · exact P.mulFunctor.map_id (F, G)
  · exact P.mulFunctor_map_involution F G

theorem involution_pow_one (z : Parity.{u}) : P.involution.pow z 1 = 𝟙 (1 : P.ModuleFunctor) := by
  unfold IdInvolution.pow
  split
  · rfl
  · ext X
    exact θ.square X

/-- The simplicial monoid of functors that products pass through, with the action of `Bℤ/2`. -/
noncomputable def monoid : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ MonCat.{u} where
  obj n := MonCat.of (P.Simplex (op n.unop.of))
  map p := MonCat.ofHom
    { toFun := ((ActionSimplex.toPresheaf _).obj P.involution.superspace).map p
      map_one' := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
        ((Category.id_comp _).trans (P.involution_pow_one _))
      map_mul' := fun _ _ => CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq <|
        (congrArg (_ ≫ ·) (P.involution_pow_mul _ _ _).symm).trans
          (P.mulFunctor.map_comp (_ ×ₘ _) (_ ×ₘ _)).symm }
  map_id n := MonCat.hom_ext (MonoidHom.ext fun F => ConcreteCategory.congr_hom
    (((ActionSimplex.toPresheaf _).obj P.involution.superspace).map_id n) F)
  map_comp p q := MonCat.hom_ext (MonoidHom.ext fun F =>
    ConcreteCategory.congr_hom
      (((ActionSimplex.toPresheaf _).obj P.involution.superspace).map_comp p q) F)

end StatementNotions.WeakProduct

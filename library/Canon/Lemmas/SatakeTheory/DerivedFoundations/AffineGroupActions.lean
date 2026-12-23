import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Actions of affine group schemes on affine schemes

The actions of the functor of points of an affine group scheme on a representable functor are the
actions of the group object on the affine scheme in Mathlib's sense.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.actedFunctorOfModObj`: an action on points.
* `SatakeTheory.DerivedFoundations.existsUnique_modObj`: every action on points comes from one action
  of the group scheme.
-/

universe v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace SatakeTheory.DerivedFoundations

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {M X : C} [MonObj M]

/-- Natural actions of the morphisms to a monoid object on those to an object are actions of the
monoid object. -/
@[reducible]
def modObjOfAction (a : ∀ Z : C, (Z ⟶ M) → (Z ⟶ X) → (Z ⟶ X))
    (comp : ∀ {Z W : C} (f : W ⟶ Z) m x, f ≫ a Z m x = a W (f ≫ m) (f ≫ x))
    (one : ∀ Z x, a Z 1 x = x) (mul : ∀ Z m n x, a Z (m * n) x = a Z m (a Z n x)) :
    ModObj M X where
  smul := a (M ⊗ X) (fst M X) (snd M X)
  one_smul := by
    change η ▷ X ≫ a (M ⊗ X) (fst M X) (snd M X) = (λ_ X).hom
    rw [comp, whiskerRight_fst, whiskerRight_snd, toUnit_unique (fst _ _) (toUnit _),
      ← Hom.one_def, one, leftUnitor_hom]
  mul_smul := by
    change μ ▷ X ≫ a (M ⊗ X) (fst M X) (snd M X) =
      (α_ M M X).hom ≫ M ◁ a (M ⊗ X) (fst M X) (snd M X) ≫ a (M ⊗ X) (fst M X) (snd M X)
    simp only [comp, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd,
      associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd]
    rw [← mul, Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]

end General

open DerivedGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (X : (CommAlgCat.{u} k)ᵒᵖ)

/-- The action of an affine group scheme on an affine scheme, on points. -/
def actedFunctorOfModObj [ModObj (op (CommAlgCat.of k H)) X] :
    ActedFunctor (affineGroupFunctor k H) where
  space := coyoneda.obj X
  act R :=
    { toFun := fun g x => (pointsMulEquiv k H R g • (show X.unop ⟶ R from x).op).unop
      map_one' := funext fun x => congrArg Quiver.Hom.unop
        ((congrArg (· • (show X.unop ⟶ R from x).op) (map_one (pointsMulEquiv k H R))).trans
          (one_smul _ _))
      map_mul' := fun g h => funext fun x => congrArg Quiver.Hom.unop
        ((congrArg (· • (show X.unop ⟶ R from x).op) (map_mul (pointsMulEquiv k H R) g h)).trans
          (mul_smul _ _ _)) }
  natural f g x := congrArg Quiver.Hom.unop
    (ModObj.comp_smul f.op (pointsMulEquiv k H _ g) (show X.unop ⟶ _ from x).op)

/-- **An action on a representable functor is an action of the affine group scheme on the affine
scheme**, and of one only. -/
theorem existsUnique_modObj (B : ActedFunctor (affineGroupFunctor k H))
    (α : B.space.CorepresentableBy X.unop) :
    ∃! _ : ModObj (op (CommAlgCat.of k H)) X, ∀ (R : CommAlgCat.{u} k)
      (g : (affineGroupFunctor k H).obj R) (x : X.unop ⟶ R),
        α.homEquiv ((actedFunctorOfModObj k H X).act R g x) = B.act R g (α.homEquiv x) := by
  let M : (CommAlgCat.{u} k)ᵒᵖ := op (CommAlgCat.of k H)
  let a : ∀ Z : (CommAlgCat.{u} k)ᵒᵖ, (Z ⟶ M) → (Z ⟶ X) → (Z ⟶ X) := fun Z m x =>
    (α.homEquiv.symm (B.act Z.unop ((pointsMulEquiv k H Z.unop).symm m) (α.homEquiv x.unop))).op
  have hcomp : ∀ {Z W : (CommAlgCat.{u} k)ᵒᵖ} (f : W ⟶ Z) m x,
      f ≫ a Z m x = a W (f ≫ m) (f ≫ x) := fun {Z W} f m x => by
    have hG : (affineGroupFunctor k H).map f.unop ((pointsMulEquiv k H Z.unop).symm m) =
        (pointsMulEquiv k H W.unop).symm (f ≫ m) := rfl
    refine Quiver.Hom.unop_inj (α.homEquiv.injective ?_)
    refine (α.homEquiv_comp f.unop _).trans (Eq.trans ?_ (α.homEquiv.apply_symm_apply _).symm)
    refine (congrArg (B.space.map f.unop) (α.homEquiv.apply_symm_apply _)).trans ?_
    rw [B.natural, hG]
    exact congrArg (B.act _ _) (α.homEquiv_comp f.unop x.unop).symm
  have hone : ∀ (Z : (CommAlgCat.{u} k)ᵒᵖ) (x : Z ⟶ X), a Z 1 x = x := fun Z x => by
    refine Quiver.Hom.unop_inj (α.homEquiv.symm_apply_eq.2 ?_)
    rw [map_one, map_one]
    rfl
  have hmul : ∀ (Z : (CommAlgCat.{u} k)ᵒᵖ) (m n : Z ⟶ M) (x : Z ⟶ X),
      a Z (m * n) x = a Z m (a Z n x) := fun Z m n x => by
    refine congrArg (fun y => (α.homEquiv.symm y).op) ?_
    rw [map_mul, map_mul]
    exact congrArg (B.act _ _) (α.homEquiv.apply_symm_apply _).symm
  let mo : ModObj M X := modObjOfAction a hcomp hone hmul
  refine ⟨mo, fun R g x => ?_, fun m' hm' => ModObj.ext _ _ ?_⟩
  · have : lift (pointsMulEquiv k H R g) x.op ≫ a (M ⊗ X) (fst M X) (snd M X) =
        a (op R) (pointsMulEquiv k H R g) x.op := by rw [hcomp, lift_fst, lift_snd]
    exact (congrArg (fun y => α.homEquiv y.unop) this).trans
      ((α.homEquiv.apply_symm_apply _).trans
        (congrArg (fun g => B.act R g (α.homEquiv x)) ((pointsMulEquiv k H R).symm_apply_apply g)))
  · have h := hm' (M ⊗ X).unop ((pointsMulEquiv k H (M ⊗ X).unop).symm (fst M X)) (snd M X).unop
    have e : (fst M X • snd M X : M ⊗ X ⟶ X) = m'.smul := by
      rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
    exact Quiver.Hom.unop_inj (α.homEquiv.injective ((congrArg (fun y : M ⊗ X ⟶ X =>
      α.homEquiv y.unop) e).symm.trans (h.trans (α.homEquiv.apply_symm_apply _).symm)))

end SatakeTheory.DerivedFoundations

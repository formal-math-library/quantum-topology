/-
The action of a product of two groups on a one-object category twisted by a pairing.
-/
import Canon.Lemmas.TensorCat.TrivialAction
import Mathlib.CategoryTheory.SingleObj

/-!
# An action twisted by a pairing

Let `χ : G → H → A` be a pairing of two groups with values in an abelian group `A`. The discrete
monoidal category of `G × H` acts on the one-object category of `A`: every object acts as the
identity functor, and the associator at `(g, h)` and `(g', h')` is `χ(g, h')`. This is a projective
action of `G × H`.

* `Published3.TensorCat.pairingRightAction`: this action.
-/

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory _root_.TensorCat

variable {G H A : Type} [Group G] [Group H] [CommGroup A]

omit [Group G] [Group H] in
/-- Two objects of `G × H` joined by a morphism are equal. -/
private theorem eq_of_prodHom {x y : DiscreteIn G × DiscreteIn H} (f : x ⟶ y) : x = y :=
  Prod.ext (DiscreteIn.eq_of_hom f.1) (DiscreteIn.eq_of_hom f.2)

/-- The right action of `G × H` on the one-object category of `A` whose associator is the
pairing `χ`. -/
@[instance_reducible]
def pairingRightAction (χ : G →* H →* A) :
    MonoidalRightAction (DiscreteIn G × DiscreteIn H) (SingleObj A) where
  actionObj m _ := m
  actionHomLeft f _ := f
  actionHomRight m _ _ _ := 𝟙 m
  actionHom f _ := f
  actionAssocIso m x y := (Groupoid.isoEquivHom m m).symm (χ x.1.as y.2.as)
  actionUnitIso m := Iso.refl m
  actionHom_def f g := (Category.comp_id f).symm
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ _ _ := rfl
  actionAssocIso_hom_naturality f g h := by
    obtain rfl := eq_of_prodHom g
    obtain rfl := eq_of_prodHom h
    exact mul_comm _ _
  actionUnitIso_hom_naturality f := (Category.id_comp f).trans (Category.comp_id f).symm
  actionHomRight_whiskerRight f c d := by
    obtain rfl := eq_of_prodHom f
    rw [Category.id_comp, Iso.hom_inv_id]
  whiskerRight_actionHomLeft c _ _ f d := by
    obtain rfl := eq_of_prodHom f
    rw [Category.id_comp, Iso.hom_inv_id]
  actionHom_associator x y z m := by
    change χ y.1.as z.2.as * χ x.1.as (y.2.as * z.2.as) * 1 =
      χ x.1.as y.2.as * χ (x.1.as * y.1.as) z.2.as
    rw [map_mul, map_mul, MonoidHom.mul_apply, mul_one, mul_comm, mul_assoc, mul_comm]
  actionHom_leftUnitor x m := by
    change (1 : A) = 1 * χ 1 x.2.as
    rw [map_one, MonoidHom.one_apply, mul_one]
  actionHom_rightUnitor x m := by
    change (1 : A) = 1 * χ x.1.as 1
    rw [map_one, mul_one]

end Published3.TensorCat

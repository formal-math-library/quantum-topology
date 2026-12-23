/-
Placing objects in degree one is a monoidal functor.
-/
import Canon.Lemmas.Published5.FamilyUnit
import Canon.Lemmas.Published5.UnitCoherence

/-!
# The part of degree one of the tensor product of families

* `Published5.FamilyTensor.Unit.singleTensorator`: the functor that places an object in degree one
  is monoidal, from the tensor product of degree one to that of families.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

universe t v u

namespace FamilyTensor

variable {G : Type t} [Monoid G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M}

attribute [local instance] isIso_inj_single_left

theorem singleMul_left {x x' : M 1} (f : x ⟶ x') (y : M 1) :
    T.whiskerRight ((single M 1).map f) ((single M 1).obj y) ≫ (T.singleMul x' y).hom =
      (T.singleMul x y).hom ≫ (single M 1).map (((T.mul (one_mul 1)).map f).app y) :=
  single_hom_ext <| (cancel_epi (T.inj ((single M 1).obj x) ((single M 1).obj y)
      (one_mul 1))).1 <| by
    rw [Pi.comp_apply, Pi.comp_apply, inj_whiskerRight_assoc, inj_singleMul, inj_singleMul_assoc,
      single_map_apply, single_map_apply]
    simp

theorem singleMul_right (x : M 1) {y y' : M 1} (f : y ⟶ y') :
    T.whiskerLeft ((single M 1).obj x) ((single M 1).map f) ≫ (T.singleMul x y').hom =
      (T.singleMul x y).hom ≫ (single M 1).map (((T.mul (one_mul 1)).obj x).map f) :=
  single_hom_ext <| (cancel_epi (T.inj ((single M 1).obj x) ((single M 1).obj y)
      (one_mul 1))).1 <| by
    rw [Pi.comp_apply, Pi.comp_apply, inj_whiskerLeft_assoc, inj_singleMul, inj_singleMul_assoc,
      single_map_apply, single_map_apply]
    simp

theorem epi_injLeft_single (x y z : M 1) :
    Epi (T.injLeft ((single M 1).obj x) ((single M 1).obj y) ((single M 1).obj z) (one_mul 1)
      (one_mul 1)) := by
  have : IsIso (T.inj (T.tensorObj ((single M 1).obj x) ((single M 1).obj y)) ((single M 1).obj z)
    (one_mul 1)) := isIso_inj_single_right _ z 1
  exact epi_comp' (f := ((T.mul (one_mul 1)).map _).app ((single M 1).obj z 1)) inferInstance
    inferInstance

theorem singleMul_assoc (x y z : M 1) :
    T.whiskerRight (T.singleMul x y).hom ((single M 1).obj z) ≫
        (T.singleMul (((T.mul (one_mul 1)).obj x).obj y) z).hom ≫
          (single M 1).map (T.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1) x y z).hom =
      T.assocHom ((single M 1).obj x) ((single M 1).obj y) ((single M 1).obj z) ≫
        T.whiskerLeft ((single M 1).obj x) (T.singleMul y z).hom ≫
          (T.singleMul x (((T.mul (one_mul 1)).obj y).obj z)).hom :=
  single_hom_ext <| by
    have := epi_injLeft_single (T := T) x y z
    rw [← cancel_epi (T.injLeft ((single M 1).obj x) ((single M 1).obj y) ((single M 1).obj z)
      (one_mul 1) (one_mul 1))]
    simp only [Pi.comp_apply]
    rw [injLeft_whiskerRight_assoc, inj_singleMul, injLeft_assocHom_assoc _ _ _ _ _ (one_mul 1)
      (one_mul 1), injRight_whiskerLeft_assoc, inj_singleMul, inj_singleMul_assoc, inj_singleMul,
      single_map_apply]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.map_inv_hom_id_app_assoc, NatTrans.naturality_assoc, Iso.map_inv_hom_id_assoc]
    rw [← T.assoc_left_assoc, ← T.assoc_middle_assoc, ← T.assoc_right_assoc]

/-- Placing objects in degree one is monoidal. -/
def Unit.singleTensorator (u : T.Unit) :
    letI := u.one.monoidalCategory
    letI := u.total.monoidalCategory
    UnitalTensorator (single M 1) :=
  letI := u.one.monoidalCategory
  letI := u.total.monoidalCategory
  { ε := Iso.refl _
    μ := T.singleMul
    μ_natural_left := singleMul_left
    μ_natural_right := fun x _ _ f => singleMul_right x f
    associativity := singleMul_assoc
    unit := (congrArg (· ≫ _) (whiskerRight_id _ _)).trans <| (Category.id_comp _).trans <|
      (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans <| (Category.id_comp _).trans <|
        (congrArg (fun f => (T.singleMul u.obj u.obj).hom ≫ (single M 1).map f)
          u.one.leftUnitor_unit).trans <|
          u.total.leftUnitor_unit.symm.trans (Category.comp_id _).symm }

end FamilyTensor

end Published5

end

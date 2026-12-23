import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Actions of a monoidal category on maps

Let `S : 𝒮 ⥤ 𝒯` be a functor on a monoidal category.  Objects `V` of `𝒮` act on the maps between
values of `S` if each map `S A ⟶ S B` gives a map `S (V ⊗ A) ⟶ S (V ⊗ B)`, in a natural and
associative way.  A map from `S A` can be recovered from one from `S 𝟙`, if `A` has a dual object.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LeftAction`: such actions.
* `SatakeTheory.MainEquivalence.LeftAction.act_unit`: the unit acts as the identity, if it acts
  injectively.
* `SatakeTheory.MainEquivalence.LeftAction.comp_eq_act_coevaluation`: maps are recovered from the
  coevaluation.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {𝒮 𝒯 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒯]

/-- The objects of `𝒮` act on the maps between the values of `S`. -/
structure LeftAction (S : 𝒮 ⥤ 𝒯) where
  /-- The action of an object on a map. -/
  act (V : 𝒮) {A B : 𝒮} (r : S.obj A ⟶ S.obj B) : S.obj (V ⊗ A) ⟶ S.obj (V ⊗ B)
  act_map (V : 𝒮) {A B : 𝒮} (a : A ⟶ B) : act V (S.map a) = S.map (V ◁ a)
  act_comp (V : 𝒮) {A B C : 𝒮} (r : S.obj A ⟶ S.obj B) (q : S.obj B ⟶ S.obj C) :
    act V (r ≫ q) = act V r ≫ act V q
  act_natural {V W : 𝒮} (v : V ⟶ W) {A B : 𝒮} (r : S.obj A ⟶ S.obj B) :
    act V r ≫ S.map (v ▷ B) = S.map (v ▷ A) ≫ act W r
  act_act (V W : 𝒮) {A B : 𝒮} (r : S.obj A ⟶ S.obj B) :
    act V (act W r) = S.map (α_ V W A).inv ≫ act (V ⊗ W) r ≫ S.map (α_ V W B).hom

namespace LeftAction

variable {S : 𝒮 ⥤ 𝒯} (J : LeftAction S)

/-- **The unit acts as the identity** if it acts injectively. -/
theorem act_unit (h : ∀ {A B : 𝒮} {r q : S.obj A ⟶ S.obj B},
    J.act (𝟙_ 𝒮) r = J.act (𝟙_ 𝒮) q → r = q) {A B : 𝒮} (r : S.obj A ⟶ S.obj B) :
    S.map (λ_ A).hom ≫ r = J.act (𝟙_ 𝒮) r ≫ S.map (λ_ B).hom := by
  refine h ?_
  rw [J.act_comp, J.act_comp, J.act_map, J.act_map, J.act_act, Category.assoc, Category.assoc,
    ← S.map_comp, triangle, J.act_natural, ← S.map_comp_assoc, triangle_assoc_comp_right]

/-- **A map is recovered from the coevaluation** of a dual object, followed by its action. -/
theorem comp_eq_act_coevaluation (h : ∀ {A B : 𝒮} {r q : S.obj A ⟶ S.obj B},
    J.act (𝟙_ 𝒮) r = J.act (𝟙_ 𝒮) q → r = q) {A B : 𝒮} (D : 𝒮) [ExactPairing D A]
    (r : S.obj A ⟶ S.obj B) : S.map (ρ_ A).hom ≫ r = J.act A (S.map (η_ D A) ≫ J.act D r) ≫
      S.map ((α_ A D B).inv ≫ ε_ D A ▷ B ≫ (λ_ B).hom) := by
  have e : S.map (λ_ A).hom ≫ r = J.act (𝟙_ 𝒮) r ≫ S.map (λ_ B).hom := J.act_unit h r
  have z : A ◁ η_ D A ≫ (α_ A D A).inv ≫ ε_ D A ▷ A ≫ (λ_ A).hom = (ρ_ A).hom := by
    simp
  rw [J.act_comp, J.act_map, J.act_act, S.map_comp, S.map_comp, Category.assoc, Category.assoc,
    Category.assoc, ← S.map_comp_assoc (α_ A D B).hom, Iso.hom_inv_id, S.map_id, Category.id_comp,
    reassoc_of% J.act_natural (ε_ D A) r, ← e, ← S.map_comp_assoc, ← S.map_comp_assoc,
    ← S.map_comp_assoc]
  simp only [Category.assoc, z]

end LeftAction

end SatakeTheory.MainEquivalence

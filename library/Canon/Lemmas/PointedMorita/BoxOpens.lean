import Canon.FactorizationHomology.BoxComparison
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Families of open subsets that consist of boxes

Boxes in `ℝⁿ` are open subsets, and the morphisms of families of boxes are those of the families of
open subsets.  So a property of families of boxes gives a full subcategory of the category of
families of open subsets, and this is equivalent to the full subcategory of families of boxes.

## Main definitions

* `FactorizationHomology.BoxTuple.opensWith Q`: the families of open subsets that consist of boxes
  with the property `Q`.
* `FactorizationHomology.BoxTuple.boxesOf Q`: the equivalence that sends such a family to its boxes.
* `FactorizationHomology.BoxTuple.boxesOfCompIso Q`: these boxes, as open subsets.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology

/-- Families with the same open subsets are isomorphic. -/
theorem OpenFam.isHom_some_of_eq {X : Type u} [TopologicalSpace X] {k : ℕ}
    {U V : Fin k → TopologicalSpace.Opens X} (h : U = V) : IsHom ⟨k, U⟩ ⟨k, V⟩ some := by
  subst h
  exact Subtype.property (𝟙 (OpenFam.mk k U))

namespace BoxTuple

variable {n : ℕ} (Q : ObjectProperty (BoxTuple n))

/-- The families of open subsets of `ℝⁿ` that consist of boxes with the property `Q`. -/
def opensWith : ObjectProperty (OpenFam (ULift.{u} (Fin n → ℝ))) := fun U =>
  ∃ B : Fin U.card → RnBox n, (∀ a, (B a).openSet = U.mem a) ∧ Q (.of B)

variable {Q}

theorem opensWith_mono {Q' : ObjectProperty (BoxTuple n)} (h : Q ≤ Q') :
    opensWith.{u} Q ≤ opensWith.{u} Q' :=
  fun _ ⟨B, hB, hQ⟩ => ⟨B, hB, h _ hQ⟩

/-- The boxes of a family of open boxes do not depend on the property. -/
theorem of_choose {Q' : ObjectProperty (BoxTuple n)} {U : OpenFam (ULift.{u} (Fin n → ℝ))}
    (h : opensWith.{u} Q U) (h' : opensWith.{u} Q' U) : Q' (.of h.choose) := by
  obtain ⟨B, hB, hQ⟩ := h'
  obtain rfl : B = h.choose := funext fun a => RnBox.set_injective
    (Set.preimage_injective.2 ULift.down_surjective (congrArg SetLike.coe
      ((hB a).trans (h.choose_spec.1 a).symm)))
  exact hQ

theorem isHom_choose_iff (U V : (opensWith.{u} Q).FullSubcategory)
    (α : Fin U.obj.card → Option (Fin V.obj.card)) :
    IsHom (.of U.property.choose) (.of V.property.choose) α ↔ OpenFam.IsHom U.obj V.obj α := by
  have hU := funext U.property.choose_spec.1
  have hV := funext V.property.choose_spec.1
  refine (isHom_opens_iff.{u} (U := .of U.property.choose) (V := .of V.property.choose)
    α).symm.trans ?_
  change OpenFam.IsHom ⟨U.obj.card, fun a => (U.property.choose a).openSet⟩
    ⟨V.obj.card, fun a => (V.property.choose a).openSet⟩ α ↔ _
  rw [hU, hV]

variable (Q)

/-- The boxes of a family of open subsets that consists of boxes. -/
def boxesOf : (opensWith.{u} Q).FullSubcategory ⥤ Q.FullSubcategory where
  obj U := ⟨.of U.property.choose, U.property.choose_spec.2⟩
  map {U V} f := ObjectProperty.homMk ⟨f.hom.1, (isHom_choose_iff U V f.hom.1).2 f.hom.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (boxesOf.{u} Q).Faithful :=
  ⟨fun h => ObjectProperty.hom_ext _ (Subtype.ext (congrArg (fun f => f.hom.1) h))⟩

instance : (boxesOf.{u} Q).Full :=
  ⟨fun {U V} f => ⟨ObjectProperty.homMk ⟨f.hom.1, (isHom_choose_iff U V f.hom.1).1 f.hom.2⟩, rfl⟩⟩

instance : (boxesOf.{u} Q).EssSurj :=
  ⟨fun B => by
    let U : (opensWith.{u} Q).FullSubcategory := ⟨opens B.obj, B.obj.box, fun _ => rfl, B.property⟩
    have h := funext U.property.choose_spec.1
    exact ⟨U, ⟨Q.isoMk {
      hom := ⟨some, (isHom_opens_iff.{u} (U := .of U.property.choose) (V := B.obj) _).1
        (OpenFam.isHom_some_of_eq h)⟩
      inv := ⟨some, (isHom_opens_iff.{u} (U := B.obj) (V := .of U.property.choose) _).1
        (OpenFam.isHom_some_of_eq h.symm)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩⟩

instance : (boxesOf.{u} Q).IsEquivalence where

/-- The boxes of a family of open subsets that consists of boxes, as open subsets. -/
def boxesOfCompIso : boxesOf.{u} Q ⋙ Q.ι ⋙ toOpenFam n ≅ (opensWith Q).ι :=
  NatIso.ofComponents (fun U => {
    hom := ⟨some, OpenFam.isHom_some_of_eq (funext U.property.choose_spec.1)⟩
    inv := ⟨some, OpenFam.isHom_some_of_eq (funext U.property.choose_spec.1).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) fun f => Subtype.ext (funext fun a => by
      change (f.hom.1 a).bind some = f.hom.1 a
      simp)

end BoxTuple

end FactorizationHomology

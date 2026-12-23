import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.TensorCat.ModuleCategory

/-!
# The columns of a monoidal category

For an endomorphism `q` of the unit object of a monoidal category `C`, the objects on which `q`
acts as the identity from the right form the column `C_{*q}`, the full subcategory on
`componentSubcategory (𝟙 _) q`. The category `C` acts on it from the left by the tensor product,
bilinearly when the tensor product is bilinear; when `C` is multifusion the column is a finite
semisimple category.

* `TensorCat.componentSubcategory_id_left`: membership in the column only restricts the right
  action of the unit object.
* `TensorCat.Column.action`: the action of `C` on the column.
* `TensorCat.Column.isFiniteAbelian`, `TensorCat.Column.isSemisimple`: finiteness and
  semisimplicity.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The identity of the unit object acts as the identity from the left, so an object lies in a
column as soon as the endomorphism acts on it as the identity from the right. -/
theorem componentSubcategory_id_left {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : X ◁ q = 𝟙 (X ⊗ 𝟙_ C)) : componentSubcategory (𝟙 _) q X :=
  ⟨id_whiskerRight _ _, h⟩

/-- A component is contained in its column. -/
theorem componentSubcategory.toColumn {p q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory p q X) : componentSubcategory (𝟙 _) q X :=
  componentSubcategory_id_left h.2

/-- A column is stable under the tensor product with any object from the left. -/
theorem componentSubcategory_tensor_column (c : C) {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory (𝟙 _) q X) : componentSubcategory (𝟙 _) q (c ⊗ X) :=
  componentSubcategory_id_left (by rw [tensor_whiskerLeft, h.2]; simp)

namespace Column

variable (q : 𝟙_ C ⟶ 𝟙_ C)

/-- The action of a monoidal category on one of its columns by the tensor product. -/
instance action : MonoidalLeftAction C (componentSubcategory (𝟙 _) q).FullSubcategory where
  actionObj c X := ⟨c ⊗ X.obj, componentSubcategory_tensor_column c X.property⟩
  actionHomLeft f X := ObjectProperty.homMk (f ▷ X.obj)
  actionHomRight c _ _ f := ObjectProperty.homMk (c ◁ f.hom)
  actionHom f g := ObjectProperty.homMk (f ⊗ₘ g.hom)
  actionHom_def f g := ObjectProperty.hom_ext _ (tensorHom_def f g.hom)
  actionAssocIso c c' X := ObjectProperty.isoMk _ (α_ c c' X.obj)
  actionUnitIso X := ObjectProperty.isoMk _ (λ_ X.obj)
  actionHomRight_id c X := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id c X.obj)
  id_actionHomLeft c X := ObjectProperty.hom_ext _ (id_whiskerRight c X.obj)
  actionHom_comp f₁ f₂ g₁ g₂ := ObjectProperty.hom_ext _
    (tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h :=
    ObjectProperty.hom_ext _ (associator_naturality f g h.hom)
  actionUnitIso_hom_naturality f := ObjectProperty.hom_ext _ (leftUnitor_naturality f.hom).symm
  whiskerLeft_actionHomLeft c _ _ f X := ObjectProperty.hom_ext _ (by
    change (c ◁ f) ▷ X.obj = (α_ _ _ _).hom ≫ c ◁ f ▷ X.obj ≫ (α_ _ _ _).inv
    simp)
  whiskerRight_actionHomLeft := fun {c c'} c'' f X => ObjectProperty.hom_ext _ (by
    change (f ▷ c'') ▷ X.obj = (α_ _ _ _).hom ≫ f ▷ (c'' ⊗ X.obj) ≫ (α_ _ _ _).inv
    simp)
  associator_actionHom c₁ c₂ c₃ X := ObjectProperty.hom_ext _ (pentagon c₁ c₂ c₃ X.obj)
  leftUnitor_actionHom c X := ObjectProperty.hom_ext _ (by
    change (λ_ c).hom ▷ X.obj = (α_ _ _ _).hom ≫ (λ_ (c ⊗ X.obj)).hom
    simp)
  rightUnitor_actionHom c X := ObjectProperty.hom_ext _ (by
    change (ρ_ c).hom ▷ X.obj = (α_ _ _ _).hom ≫ c ◁ (λ_ X.obj).hom
    simp)

section Linear

variable [Preadditive C] [MonoidalPreadditive C]
  (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The action on a column is bilinear. -/
instance actionLinear :
    ActionLinear k C (componentSubcategory (𝟙 _) q).FullSubcategory where
  add_actionHomLeft f g X :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f g)
  actionHomRight_add c _ _ f g :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  smul_actionHomLeft r _ _ f X :=
    ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight r f X.obj)
  actionHomRight_smul r c _ _ f :=
    ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul c r f.hom)

end Linear

section Finite

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsMultifusion k C]

include k in
/-- The columns of a multifusion category are finite abelian categories. -/
theorem isFiniteAbelian :
    IsFiniteAbelian k (componentSubcategory (𝟙 _) q).FullSubcategory :=
  SemisimpleAbelian.isFiniteAbelian_fullSubcategory k _

include k in
/-- The columns of a multifusion category are semisimple. -/
theorem isSemisimple : IsSemisimple (componentSubcategory (𝟙 _) q).FullSubcategory :=
  SemisimpleAbelian.isSemisimple_fullSubcategory k _

end Finite

end Column

end TensorCat

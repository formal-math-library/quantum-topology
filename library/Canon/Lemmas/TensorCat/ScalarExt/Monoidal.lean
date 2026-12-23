/-
The monoidal structure of the extension of scalars of a linear monoidal category.
-/
import Canon.Lemmas.TensorCat.ScalarExt.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal structure of an extension of scalars

Let `C` be a `k`-linear monoidal category whose tensor product is `k`-bilinear on morphisms, and
`L` a commutative `k`-algebra. The extension of scalars `TensorCat.ScalarExt k L C` is an
`L`-linear monoidal category: the tensor product of objects is that of `C`, a whiskering acts on
the second factor of `L ⊗[k] (X ⟶ Y)`, and the associator and the unitors are the images of
those of `C`.

* `TensorCat.ScalarExt.monoidalCategory`, `monoidalPreadditive`, `monoidalLinear`: the monoidal
  structure, additive and `L`-linear in each variable.
* `TensorCat.ScalarExt.whiskerLeft_homMk`, `homMk_whiskerRight`: the whiskerings of a tensor
  `a ⊗ f`.
* `TensorCat.ScalarExt.retract_whiskerLeft`, `retract_whiskerRight`: the retraction of morphisms
  along a `k`-linear map `L → k` commutes with the whiskerings.
-/

universe w w' v u

namespace TensorCat.ScalarExt

open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The tensor product of the extension of scalars: that of `C` on objects, the whiskerings of
`C` on the second factor of `L ⊗[k] (X ⟶ Y)`, and the images of the associator and of the
unitors of `C`. -/
noncomputable instance monoidalCategoryStruct : MonoidalCategoryStruct (ScalarExt k L C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ s := LinearMap.lTensor L ((tensorLeft X.obj).mapLinearMap k) s
  whiskerRight s Y := LinearMap.lTensor L ((tensorRight Y.obj).mapLinearMap k) s
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := (embedding k L C).mapIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (embedding k L C).mapIso (λ_ X.obj)
  rightUnitor X := (embedding k L C).mapIso (ρ_ X.obj)

/-- Whiskering a tensor `a ⊗ f` on the left: `X ◁ (a ⊗ f) = a ⊗ (X ◁ f)`. -/
@[simp]
theorem whiskerLeft_homMk (X : ScalarExt k L C) {Y Z : ScalarExt k L C} (a : L)
    (f : Y.obj ⟶ Z.obj) : X ◁ homMk a f = homMk a (X.obj ◁ f) :=
  rfl

/-- Whiskering a tensor `a ⊗ f` on the right: `(a ⊗ f) ▷ Z = a ⊗ (f ▷ Z)`. -/
@[simp]
theorem homMk_whiskerRight {X Y : ScalarExt k L C} (a : L) (f : X.obj ⟶ Y.obj)
    (Z : ScalarExt k L C) : homMk a f ▷ Z = homMk a (f ▷ Z.obj) :=
  rfl

/-- The associator of the extension of scalars is the image of that of `C`. -/
theorem associator_hom (X Y Z : ScalarExt k L C) :
    (α_ X Y Z).hom = homMk 1 (α_ X.obj Y.obj Z.obj).hom :=
  rfl

/-- The left unitor of the extension of scalars is the image of that of `C`. -/
theorem leftUnitor_hom (X : ScalarExt k L C) : (λ_ X).hom = homMk 1 (λ_ X.obj).hom :=
  rfl

/-- The right unitor of the extension of scalars is the image of that of `C`. -/
theorem rightUnitor_hom (X : ScalarExt k L C) : (ρ_ X).hom = homMk 1 (ρ_ X.obj).hom :=
  rfl

/-- Left whiskering in the extension of scalars is additive in the morphism. -/
private theorem whiskerLeft_add' (X : ScalarExt k L C) {Y Z : ScalarExt k L C} (s t : Y ⟶ Z) :
    X ◁ (s + t) = X ◁ s + X ◁ t :=
  map_add (LinearMap.lTensor L ((tensorLeft X.obj).mapLinearMap k)) s t

/-- Right whiskering in the extension of scalars is additive in the morphism. -/
private theorem add_whiskerRight' {X Y : ScalarExt k L C} (s t : X ⟶ Y) (Z : ScalarExt k L C) :
    (s + t) ▷ Z = s ▷ Z + t ▷ Z :=
  map_add (LinearMap.lTensor L ((tensorRight Z.obj).mapLinearMap k)) s t

/-- Left whiskering in the extension of scalars preserves composition; it is checked on the
generators `a ⊗ f` and extended by additivity. -/
private theorem whiskerLeft_comp' (X : ScalarExt k L C) {Y Z W : ScalarExt k L C} (s : Y ⟶ Z)
    (t : Z ⟶ W) : X ◁ (s ≫ t) = X ◁ s ≫ X ◁ t := by
  induction s using hom_induction with
  | homMk a f =>
    induction t using hom_induction with
    | homMk b g =>
      rw [homMk_comp_homMk, whiskerLeft_homMk, whiskerLeft_homMk, whiskerLeft_homMk,
        homMk_comp_homMk, MonoidalCategory.whiskerLeft_comp]
    | add x y hx hy =>
      rw [Preadditive.comp_add, whiskerLeft_add', whiskerLeft_add', Preadditive.comp_add, hx, hy]
  | add x y hx hy =>
    rw [Preadditive.add_comp, whiskerLeft_add', whiskerLeft_add', Preadditive.add_comp, hx, hy]

/-- Right whiskering in the extension of scalars preserves composition; it is checked on the
generators `a ⊗ f` and extended by additivity. -/
private theorem comp_whiskerRight' {X Y Z : ScalarExt k L C} (s : X ⟶ Y) (t : Y ⟶ Z)
    (W : ScalarExt k L C) : (s ≫ t) ▷ W = s ▷ W ≫ t ▷ W := by
  induction s using hom_induction with
  | homMk a f =>
    induction t using hom_induction with
    | homMk b g =>
      rw [homMk_comp_homMk, homMk_whiskerRight, homMk_whiskerRight, homMk_whiskerRight,
        homMk_comp_homMk, MonoidalCategory.comp_whiskerRight]
    | add x y hx hy =>
      rw [Preadditive.comp_add, add_whiskerRight', add_whiskerRight', Preadditive.comp_add, hx,
        hy]
  | add x y hx hy =>
    rw [Preadditive.add_comp, add_whiskerRight', add_whiskerRight', Preadditive.add_comp, hx, hy]

/-- The exchange law of the two whiskerings in the extension of scalars; on generators it is the
exchange law of `C` together with commutativity of `L`. -/
@[reassoc]
private theorem whisker_exchange' {W X Y Z : ScalarExt k L C} (s : W ⟶ X) (t : Y ⟶ Z) :
    W ◁ t ≫ s ▷ Z = s ▷ Y ≫ X ◁ t := by
  induction s using hom_induction with
  | homMk a f =>
    induction t using hom_induction with
    | homMk b g =>
      rw [whiskerLeft_homMk, homMk_whiskerRight, whiskerLeft_homMk, homMk_whiskerRight,
        homMk_comp_homMk, homMk_comp_homMk, mul_comm, MonoidalCategory.whisker_exchange]
    | add x y hx hy =>
      rw [whiskerLeft_add', whiskerLeft_add', Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  | add x y hx hy =>
    rw [add_whiskerRight', add_whiskerRight', Preadditive.add_comp, Preadditive.comp_add, hx, hy]

/-- The associator of the extension of scalars is natural in its first variable. -/
@[reassoc]
private theorem associator_naturality_left' {X X' : ScalarExt k L C} (s : X ⟶ X')
    (Y Z : ScalarExt k L C) :
    s ▷ Y ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ s ▷ (Y ⊗ Z) := by
  induction s using hom_induction with
  | homMk a f =>
    rw [homMk_whiskerRight, homMk_whiskerRight, homMk_whiskerRight, associator_hom,
      associator_hom, homMk_comp_homMk, homMk_comp_homMk, mul_one, one_mul]
    exact congrArg _ (MonoidalCategory.associator_naturality_left f Y.obj Z.obj)
  | add x y hx hy =>
    rw [add_whiskerRight', add_whiskerRight', add_whiskerRight', Preadditive.add_comp,
      Preadditive.comp_add, hx, hy]

/-- The associator of the extension of scalars is natural in its middle variable. -/
@[reassoc]
private theorem associator_naturality_middle' (X : ScalarExt k L C) {Y Y' : ScalarExt k L C}
    (s : Y ⟶ Y') (Z : ScalarExt k L C) :
    (X ◁ s) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ s ▷ Z := by
  induction s using hom_induction with
  | homMk a f =>
    rw [whiskerLeft_homMk, homMk_whiskerRight, homMk_whiskerRight, whiskerLeft_homMk,
      associator_hom, associator_hom, homMk_comp_homMk, homMk_comp_homMk, mul_one, one_mul]
    exact congrArg _ (MonoidalCategory.associator_naturality_middle X.obj f Z.obj)
  | add x y hx hy =>
    rw [whiskerLeft_add', add_whiskerRight', add_whiskerRight', whiskerLeft_add',
      Preadditive.add_comp, Preadditive.comp_add, hx, hy]

/-- The associator of the extension of scalars is natural in its last variable. -/
private theorem associator_naturality_right' (X Y : ScalarExt k L C) {Z Z' : ScalarExt k L C}
    (s : Z ⟶ Z') : (X ⊗ Y) ◁ s ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ Y ◁ s := by
  induction s using hom_induction with
  | homMk a f =>
    rw [whiskerLeft_homMk, whiskerLeft_homMk, whiskerLeft_homMk, associator_hom, associator_hom,
      homMk_comp_homMk, homMk_comp_homMk, mul_one, one_mul]
    exact congrArg _ (MonoidalCategory.associator_naturality_right X.obj Y.obj f)
  | add x y hx hy =>
    rw [whiskerLeft_add', whiskerLeft_add', whiskerLeft_add', Preadditive.add_comp,
      Preadditive.comp_add, hx, hy]

/-- The tensor product of two morphisms of the extension of scalars is, by definition, a right
whiskering followed by a left whiskering. -/
private theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : ScalarExt k L C} (s : X₁ ⟶ Y₁) (t : X₂ ⟶ Y₂) :
    s ⊗ₘ t = s ▷ X₂ ≫ Y₁ ◁ t :=
  rfl

/-- Left whiskering of an identity of the extension of scalars is an identity. -/
private theorem whiskerLeft_id' (X Y : ScalarExt k L C) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  rw [id_def, whiskerLeft_homMk, MonoidalCategory.whiskerLeft_id]
  rfl

/-- Right whiskering of an identity of the extension of scalars is an identity. -/
private theorem id_whiskerRight' (X Y : ScalarExt k L C) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  rw [id_def, homMk_whiskerRight, MonoidalCategory.id_whiskerRight]
  rfl

/-- The extension of scalars of a linear monoidal category with a bilinear tensor product is a
monoidal category. -/
noncomputable instance monoidalCategory : MonoidalCategory (ScalarExt k L C) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    rw [tensorHom_eq, id_whiskerRight', whiskerLeft_id', Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc,
      whisker_exchange'_assoc]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc,
      associator_naturality_right', associator_naturality_middle'_assoc,
      associator_naturality_left'_assoc]
  leftUnitor_naturality s := by
    induction s using hom_induction with
    | homMk a f =>
      rw [whiskerLeft_homMk, leftUnitor_hom, leftUnitor_hom, homMk_comp_homMk, homMk_comp_homMk,
        mul_one, one_mul]
      exact congrArg _ (MonoidalCategory.leftUnitor_naturality f)
    | add x y hx hy => rw [whiskerLeft_add', Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  rightUnitor_naturality s := by
    induction s using hom_induction with
    | homMk a f =>
      rw [homMk_whiskerRight, rightUnitor_hom, rightUnitor_hom, homMk_comp_homMk,
        homMk_comp_homMk, mul_one, one_mul]
      exact congrArg _ (MonoidalCategory.rightUnitor_naturality f)
    | add x y hx hy => rw [add_whiskerRight', Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  pentagon W X Y Z := by
    rw [associator_hom, associator_hom, associator_hom, associator_hom, associator_hom,
      homMk_whiskerRight, whiskerLeft_homMk, homMk_comp_homMk, homMk_comp_homMk,
      homMk_comp_homMk, mul_one, mul_one]
    exact congrArg _ (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := by
    rw [associator_hom, leftUnitor_hom, rightUnitor_hom, homMk_whiskerRight, whiskerLeft_homMk,
      homMk_comp_homMk, mul_one]
    exact congrArg _ (MonoidalCategory.triangle X.obj Y.obj)

/-- The tensor product of the extension of scalars is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (ScalarExt k L C) where
  whiskerLeft_zero {X _ _} := map_zero (LinearMap.lTensor L ((tensorLeft X.obj).mapLinearMap k))
  zero_whiskerRight {X _ _} :=
    map_zero (LinearMap.lTensor L ((tensorRight X.obj).mapLinearMap k))
  whiskerLeft_add s t := whiskerLeft_add' _ s t
  add_whiskerRight s t := add_whiskerRight' s t _

/-- The tensor product of the extension of scalars is `L`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear L (ScalarExt k L C) where
  whiskerLeft_smul X Y Z r s := by
    induction s using hom_induction with
    | homMk a f => rw [smul_homMk, whiskerLeft_homMk, whiskerLeft_homMk, smul_homMk]
    | add x y hx hy => rw [smul_add, whiskerLeft_add', whiskerLeft_add', hx, hy, smul_add]
  smul_whiskerRight r {Y Z} s X := by
    induction s using hom_induction with
    | homMk a f => rw [smul_homMk, homMk_whiskerRight, homMk_whiskerRight, smul_homMk]
    | add x y hx hy => rw [smul_add, add_whiskerRight', add_whiskerRight', hx, hy, smul_add]

/-- The retraction of morphisms along a `k`-linear map `L → k` commutes with a whiskering on
the left. -/
theorem retract_whiskerLeft (ρ : L →ₗ[k] k) (X : ScalarExt k L C) {Y Z : ScalarExt k L C}
    (s : Y ⟶ Z) : retract ρ (X ◁ s) = X.obj ◁ retract ρ s := by
  induction s using hom_induction with
  | homMk a f =>
    rw [whiskerLeft_homMk, retract_homMk, retract_homMk, MonoidalLinear.whiskerLeft_smul]
  | add x y hx hy =>
    rw [MonoidalPreadditive.whiskerLeft_add, map_add, map_add, hx, hy,
      MonoidalPreadditive.whiskerLeft_add]

/-- The retraction of morphisms along a `k`-linear map `L → k` commutes with a whiskering on
the right. -/
theorem retract_whiskerRight (ρ : L →ₗ[k] k) {X Y : ScalarExt k L C} (s : X ⟶ Y)
    (Z : ScalarExt k L C) : retract ρ (s ▷ Z) = retract ρ s ▷ Z.obj := by
  induction s using hom_induction with
  | homMk a f =>
    rw [homMk_whiskerRight, retract_homMk, retract_homMk, MonoidalLinear.smul_whiskerRight]
  | add x y hx hy =>
    rw [MonoidalPreadditive.add_whiskerRight, map_add, map_add, hx, hy,
      MonoidalPreadditive.add_whiskerRight]

end TensorCat.ScalarExt

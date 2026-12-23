/-
Alpha-induction: a braided category acting on a module category maps, by a braided
monoidal functor, to the Drinfeld centre of the dual category.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Canon.TensorCat.ModuleEnd

/-!
# Alpha-induction into the centre of the dual category

Let `C` be a braided monoidal category acting on a category `M`. For an object `X` of `C` the
functor `X ⊙ₗ - : M ⥤ M` is a `C`-module functor through the braiding,
`c ⊙ₗ X ⊙ₗ m ≅ (c ⊗ X) ⊙ₗ m ≅ (X ⊗ c) ⊙ₗ m ≅ X ⊙ₗ c ⊙ₗ m`, and the module structure of any
module endofunctor `U` gives a half-braiding `X ⊙ₗ U m ≅ U (X ⊙ₗ m)`. This defines a braided
monoidal functor `TensorCat.alphaInduction k C M : C ⥤ Center (ModuleEnd k C M)`.

## Main declarations

* `TensorCat.leftLinearOfIso`: a module structure on a functor from a coherent family of
  isomorphisms.
* `TensorCat.braidAction`: the isomorphism `c ⊙ₗ X ⊙ₗ m ≅ X ⊙ₗ c ⊙ₗ m` of the braiding.
* `TensorCat.alphaObj`, `TensorCat.alphaCenterObj`, `TensorCat.alphaInduction` with its
  instances `Functor.Monoidal` and `Functor.Braided`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section LeftLinearOfIso

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- A module structure on a functor from a family of isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` that is
natural in both variables and compatible with the associativity and unit constraints. -/
@[instance_reducible]
def leftLinearOfIso (F : M ⥤ M) (e : ∀ (c : C) (m : M), c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m))
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      f ⊵ₗ F.obj m ≫ (e c' m).hom = (e c m).hom ≫ F.map (f ⊵ₗ m))
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      c ⊴ₗ F.map f ≫ (e c m').hom = (e c m).hom ≫ F.map (c ⊴ₗ f))
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
        (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).hom ≫ (e c (c' ⊙ₗ m)).hom)
    (unitality : ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ C) m).hom ≫ F.map (λₗ m).hom) :
    F.LeftLinear C where
  μₗ c m := (e c m).hom
  δₗ c m := (e c m).inv
  μₗ_naturality_left := naturality_left
  μₗ_naturality_right := naturality_right
  μₗ_associativity := associativity
  μₗ_unitality := unitality
  δₗ_naturality_left := by
    intro c c' f m
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δₗ_naturality_right := by
    intro c m m' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δₗ_associativity := by
    intro c c' m
    rw [Iso.inv_comp_eq, reassoc_of% associativity c c' m, Iso.hom_inv_id_assoc,
      ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

end LeftLinearOfIso

section Coherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The action of an associator of `C`, in terms of the associativity constraints of the
action. -/
theorem associator_hom_actionHomLeft (c₁ c₂ c₃ : C) (m : M) :
    (α_ c₁ c₂ c₃).hom ⊵ₗ m = (αₗ (c₁ ⊗ c₂) c₃ m).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ m)).hom ≫
      c₁ ⊴ₗ (αₗ c₂ c₃ m).inv ≫ (αₗ c₁ (c₂ ⊗ c₃) m).inv := by
  have h := associator_actionHom c₁ c₂ c₃ m
  rw [← reassoc_of% h]
  simp

/-- The action of an inverse associator of `C`, in terms of the associativity constraints of
the action. -/
theorem associator_inv_actionHomLeft (c₁ c₂ c₃ : C) (m : M) :
    (α_ c₁ c₂ c₃).inv ⊵ₗ m = (αₗ c₁ (c₂ ⊗ c₃) m).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ m).hom ≫
      (αₗ c₁ c₂ (c₃ ⊙ₗ m)).inv ≫ (αₗ (c₁ ⊗ c₂) c₃ m).inv := by
  rw [← cancel_epi ((α_ c₁ c₂ c₃).hom ⊵ₗ m), hom_inv_actionHomLeft,
    associator_hom_actionHomLeft]
  simp

/-- The action of an inverse right unitor of `C`, in terms of the constraints of the action. -/
theorem rightUnitor_inv_actionHomLeft (c : C) (m : M) :
    (ρ_ c).inv ⊵ₗ m = c ⊴ₗ (λₗ m).inv ≫ (αₗ c (𝟙_ C) m).inv := by
  rw [← cancel_epi ((ρ_ c).hom ⊵ₗ m), hom_inv_actionHomLeft, rightUnitor_actionHom]
  simp

/-- The action of an inverse left unitor of `C`, in terms of the constraints of the action. -/
theorem leftUnitor_inv_actionHomLeft (c : C) (m : M) :
    (λ_ c).inv ⊵ₗ m = (λₗ (c ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) c m).inv := by
  rw [← cancel_epi ((λ_ c).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom]
  simp

end Coherence

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The isomorphism `c ⊙ₗ X ⊙ₗ m ≅ X ⊙ₗ c ⊙ₗ m` given by the braiding `β_ c X`. -/
def braidAction (c X : C) (m : M) : c ⊙ₗ X ⊙ₗ m ≅ X ⊙ₗ c ⊙ₗ m where
  hom := (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom
  inv := (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The braiding isomorphism of the action, unfolded. -/
theorem braidAction_hom (c X : C) (m : M) :
    (braidAction c X m).hom = (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom := rfl

/-- The inverse of the braiding isomorphism of the action, unfolded. -/
theorem braidAction_inv (c X : C) (m : M) :
    (braidAction c X m).inv = (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom := rfl

/-- The braiding isomorphism of the action is natural in the object that is braided past. -/
theorem braidAction_naturality_left {c c' : C} (f : c ⟶ c') (X : C) (m : M) :
    f ⊵ₗ (X ⊙ₗ m) ≫ (braidAction c' X m).hom = (braidAction c X m).hom ≫ X ⊴ₗ (f ⊵ₗ m) := by
  rw [braidAction_hom, braidAction_hom, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, BraidedCategory.braiding_naturality_left,
    comp_actionHomLeft_assoc, whiskerLeft_actionHomLeft]
  simp

/-- The braiding isomorphism of the action is natural in the object of the module category. -/
theorem braidAction_naturality_right (c X : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ (X ⊴ₗ f) ≫ (braidAction c X m').hom = (braidAction c X m).hom ≫ X ⊴ₗ (c ⊴ₗ f) := by
  have h1 : c ⊴ₗ X ⊴ₗ f ≫ (αₗ c X m').inv = (αₗ c X m).inv ≫ (c ⊗ X) ⊴ₗ f := by simp
  have h2 : (αₗ X c m).hom ≫ X ⊴ₗ c ⊴ₗ f = (X ⊗ c) ⊴ₗ f ≫ (αₗ X c m').hom := by simp
  rw [braidAction_hom, braidAction_hom, reassoc_of% h1, Category.assoc, Category.assoc, h2,
    ← action_exchange_assoc]

/-- The braiding isomorphism of the action for a tensor product `c ⊗ c'`: the hexagon identity
of the braiding, transported to the action. -/
theorem braidAction_associativity (c c' X : C) (m : M) :
    (braidAction (c ⊗ c') X m).hom ≫ X ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ (braidAction c' X m).hom ≫
        (braidAction c X (c' ⊙ₗ m)).hom := by
  simp [braidAction_hom, associator_hom_actionHomLeft, associator_inv_actionHomLeft]

/-- The braiding isomorphism of the action for the unit object is the unit constraint. -/
theorem braidAction_unitality (X : C) (m : M) :
    (λₗ (X ⊙ₗ m)).hom = (braidAction (𝟙_ C) X m).hom ≫ X ⊴ₗ (λₗ m).hom := by
  simp [braidAction_hom, rightUnitor_inv_actionHomLeft]

/-- The braiding isomorphism of the action is natural in the acting object. -/
theorem braidAction_naturality_middle (c : C) {X Y : C} (f : X ⟶ Y) (m : M) :
    c ⊴ₗ (f ⊵ₗ m) ≫ (braidAction c Y m).hom = (braidAction c X m).hom ≫ f ⊵ₗ (c ⊙ₗ m) := by
  have h1 : c ⊴ₗ f ⊵ₗ m ≫ (αₗ c Y m).inv = (αₗ c X m).inv ≫ (c ◁ f) ⊵ₗ m := by simp
  rw [braidAction_hom, braidAction_hom, reassoc_of% h1, ← comp_actionHomLeft_assoc,
    BraidedCategory.braiding_naturality_right, comp_actionHomLeft_assoc, actionHomLeft_action]
  simp

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The lineator of a module functor commutes with the braiding isomorphisms. -/
theorem μₗ_braidAction (U : M ⥤ M) [U.LaxLeftLinear C] (c X : C) (m : M) :
    c ⊴ₗ μₗ U X m ≫ μₗ U c (X ⊙ₗ m) ≫ U.map (braidAction c X m).hom =
      (braidAction c X (U.obj m)).hom ≫ X ⊴ₗ μₗ U c m ≫ μₗ U X (c ⊙ₗ m) := by
  rw [braidAction_hom, braidAction_hom, U.map_comp, U.map_comp, μₗ_associativity_inv_assoc,
    ← μₗ_naturality_left_assoc, μₗ_associativity]
  simp

end Braided

section AlphaInduction

variable (k : Type w) [Ring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The module structure on the functor `X ⊙ₗ -` given by the braiding of `C`. -/
@[instance_reducible]
def actionLeftLeftLinear (X : C) : (actionLeft M X).LeftLinear C :=
  leftLinearOfIso (actionLeft M X) (fun c m => braidAction c X m)
    (fun f m => braidAction_naturality_left f X m)
    (fun c _ _ f => braidAction_naturality_right c X f)
    (fun c c' m => braidAction_associativity c c' X m)
    (fun m => braidAction_unitality X m)

/-- The module endofunctor `X ⊙ₗ -` of a module category over a braided category. -/
def alphaObj (X : C) : ModuleEnd k C M where
  toFunctor := actionLeft M X
  additive := ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
  linear := ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
  preservesFiniteColimits := inferInstance
  leftLinear := actionLeftLeftLinear C M X

variable {C M}

/-- The module endofunctor of `X` sends `m` to `X ⊙ₗ m`. -/
@[simp]
theorem alphaObj_toFunctor_obj (X : C) (m : M) :
    (alphaObj k C M X).toFunctor.obj m = X ⊙ₗ m := rfl

/-- The module endofunctor of `X` sends `f` to `X ⊴ₗ f`. -/
@[simp]
theorem alphaObj_toFunctor_map (X : C) {m m' : M} (f : m ⟶ m') :
    (alphaObj k C M X).toFunctor.map f = X ⊴ₗ f := rfl

/-- The module structure of `X ⊙ₗ -` is the braiding isomorphism of the action. -/
theorem μₗ_alphaObj (X c : C) (m : M) :
    μₗ (alphaObj k C M X).toFunctor c m = (braidAction c X m).hom := rfl

/-- The inverse module structure of `X ⊙ₗ -` is the inverse braiding isomorphism. -/
theorem δₗ_alphaObj (X c : C) (m : M) :
    δₗ (alphaObj k C M X).toFunctor c m = (braidAction c X m).inv := rfl

variable (M) in
/-- The morphism of module endofunctors `X ⊙ₗ - ⟶ Y ⊙ₗ -` given by a morphism `X ⟶ Y`. -/
def alphaMap {X Y : C} (f : X ⟶ Y) : alphaObj k C M X ⟶ alphaObj k C M Y :=
  ⟨(curriedAction C M).map f, fun c m => by
    change (braidAction c X m).inv ≫ c ⊴ₗ (f ⊵ₗ m) = f ⊵ₗ (c ⊙ₗ m) ≫ (braidAction c Y m).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact braidAction_naturality_middle c f m⟩

/-- The components of the morphism of module endofunctors given by `f` are `f ⊵ₗ m`. -/
@[simp]
theorem natTrans_alphaMap_app {X Y : C} (f : X ⟶ Y) (m : M) :
    (ModuleEnd.natTrans (alphaMap k M f)).app m = f ⊵ₗ m := rfl

/-- The half-braiding of `X ⊙ₗ -` with a module endofunctor `U`, given by the module structure
of `U`: the isomorphisms `X ⊙ₗ U m ≅ U (X ⊙ₗ m)`. -/
def alphaHalfBraidingIso (X : C) (U : ModuleEnd k C M) :
    alphaObj k C M X ⊗ U ≅ U ⊗ alphaObj k C M X :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => μₗIso U.toFunctor X m) (fun {m m'} f => by
      change X ⊴ₗ U.toFunctor.map f ≫ μₗ U.toFunctor X m' =
        μₗ U.toFunctor X m ≫ U.toFunctor.map (X ⊴ₗ f)
      exact μₗ_naturality_right U.toFunctor X f)) (fun c m => by
    change (X ⊴ₗ δₗ U.toFunctor c m ≫ (braidAction c X (U.toFunctor.obj m)).inv) ≫
        c ⊴ₗ μₗ U.toFunctor X m =
      μₗ U.toFunctor X (c ⊙ₗ m) ≫ U.toFunctor.map (braidAction c X m).inv ≫
        δₗ U.toFunctor c (X ⊙ₗ m)
    have h := μₗ_braidAction U.toFunctor c X m
    rw [← cancel_mono (μₗ U.toFunctor c (X ⊙ₗ m) ≫ U.toFunctor.map (braidAction c X m).hom)]
    simp only [Category.assoc]
    rw [h]
    simp [← Functor.map_comp, ← actionHomRight_comp_assoc])

/-- The components of the half-braiding of `X ⊙ₗ -` with `U` are the lineators of `U`. -/
@[simp]
theorem natTrans_alphaHalfBraidingIso_hom_app (X : C) (U : ModuleEnd k C M) (m : M) :
    (ModuleEnd.natTrans (alphaHalfBraidingIso k X U).hom).app m = μₗ U.toFunctor X m := rfl

/-- The components of the inverse half-braiding of `X ⊙ₗ -` with `U`. -/
@[simp]
theorem natTrans_alphaHalfBraidingIso_inv_app (X : C) (U : ModuleEnd k C M) (m : M) :
    (ModuleEnd.natTrans (alphaHalfBraidingIso k X U).inv).app m = δₗ U.toFunctor X m := rfl

/-- The identity of `X` gives the identity of `X ⊙ₗ -`. -/
@[simp]
theorem alphaMap_id (X : C) : alphaMap k M (𝟙 X) = 𝟙 (alphaObj k C M X) := by
  ext m
  simp

/-- Composition in `C` gives composition of morphisms of module endofunctors. -/
@[simp]
theorem alphaMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    alphaMap k M (f ≫ g) = alphaMap k M f ≫ alphaMap k M g := by
  ext m
  simp

variable (C M) in
/-- The object of the Drinfeld centre of the dual category given by `X ⊙ₗ -`. -/
def alphaCenterObj (X : C) : Center (ModuleEnd k C M) :=
  ⟨alphaObj k C M X,
    { β := fun U => alphaHalfBraidingIso k X U
      monoidal := fun U U' => by
        ext m
        simp [ModuleEnd.μₗ_tensorObj]
      naturality := fun {U U'} f => by
        ext m
        simp [ModuleEnd.natTrans_μₗ] }⟩

/-- The object of the dual category under the central object of `X`. -/
@[simp]
theorem alphaCenterObj_fst (X : C) : (alphaCenterObj k C M X).1 = alphaObj k C M X := rfl

/-- The half-braiding of the central object of `X`. -/
@[simp]
theorem alphaCenterObj_β (X : C) (U : ModuleEnd k C M) :
    (alphaCenterObj k C M X).2.β U = alphaHalfBraidingIso k X U := rfl

variable (C M) in
/-- Alpha-induction: the functor from a braided category `C` acting on `M` to the Drinfeld
centre of the dual category, sending `X` to the module endofunctor `X ⊙ₗ -`. -/
def alphaInduction : C ⥤ Center (ModuleEnd k C M) where
  obj X := alphaCenterObj k C M X
  map {X Y} f :=
    { f := alphaMap k M f
      comm := fun U => by
        ext m
        simp }
  map_id X := Center.ext _ _ (alphaMap_id k X)
  map_comp f g := Center.ext _ _ (alphaMap_comp k f g)

/-- Alpha-induction on objects. -/
@[simp]
theorem alphaInduction_obj (X : C) : (alphaInduction k C M).obj X = alphaCenterObj k C M X := rfl

/-- Alpha-induction on morphisms. -/
@[simp]
theorem alphaInduction_map_f {X Y : C} (f : X ⟶ Y) :
    ((alphaInduction k C M).map f).f = alphaMap k M f := rfl

/-- The unit of the dual category is isomorphic to `𝟙_ C ⊙ₗ -`, by the unit constraint of the
action. -/
def alphaUnitIso : 𝟙_ (ModuleEnd k C M) ≅ alphaObj k C M (𝟙_ C) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (λₗ m).symm) (fun {m m'} f => by
      change f ≫ (λₗ m').inv = (λₗ m).inv ≫ 𝟙_ C ⊴ₗ f
      exact (actionUnitIso_inv_naturality f).symm)) (fun c m => by
    change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ (λₗ m).inv =
      (λₗ (c ⊙ₗ m)).inv ≫ (braidAction c (𝟙_ C) m).inv
    simp [braidAction_inv, rightUnitor_inv_actionHomLeft])

/-- The components of the unit isomorphism are the inverse unit constraints. -/
@[simp]
theorem natTrans_alphaUnitIso_hom_app (m : M) :
    (ModuleEnd.natTrans (alphaUnitIso k (C := C) (M := M)).hom).app m = (λₗ m).inv := rfl

/-- The components of the inverse unit isomorphism are the unit constraints. -/
@[simp]
theorem natTrans_alphaUnitIso_inv_app (m : M) :
    (ModuleEnd.natTrans (alphaUnitIso k (C := C) (M := M)).inv).app m = (λₗ m).hom := rfl

variable (M) in
/-- The composite of `X ⊙ₗ -` and `Y ⊙ₗ -` is isomorphic to `(X ⊗ Y) ⊙ₗ -`, by the
associativity constraint of the action. -/
def alphaTensorIso (X Y : C) :
    alphaObj k C M X ⊗ alphaObj k C M Y ≅ alphaObj k C M (X ⊗ Y) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (αₗ X Y m).symm) (fun {m m'} f => by
      change X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y m').inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f
      simp)) (fun c m => by
    change (X ⊴ₗ (braidAction c Y m).inv ≫ (braidAction c X (Y ⊙ₗ m)).inv) ≫
        c ⊴ₗ (αₗ X Y m).inv =
      (αₗ X Y (c ⊙ₗ m)).inv ≫ (braidAction c (X ⊗ Y) m).inv
    simp [braidAction_inv, associator_hom_actionHomLeft, associator_inv_actionHomLeft])

/-- The components of the tensor isomorphism are the inverse associativity constraints. -/
@[simp]
theorem natTrans_alphaTensorIso_hom_app (X Y : C) (m : M) :
    (ModuleEnd.natTrans (alphaTensorIso k M X Y).hom).app m = (αₗ X Y m).inv := rfl

/-- The components of the inverse tensor isomorphism are the associativity constraints. -/
@[simp]
theorem natTrans_alphaTensorIso_inv_app (X Y : C) (m : M) :
    (ModuleEnd.natTrans (alphaTensorIso k M X Y).inv).app m = (αₗ X Y m).hom := rfl

/-- The unit isomorphism is compatible with the half-braidings. -/
theorem alphaUnitIso_comm (U : ModuleEnd k C M) :
    ((alphaUnitIso k).hom ▷ U) ≫ ((alphaCenterObj k C M (𝟙_ C)).2.β U).hom =
      ((𝟙_ (Center (ModuleEnd k C M))).2.β U).hom ≫ (U ◁ (alphaUnitIso k).hom) := by
  refine ModuleEnd.hom_ext (fun m => ?_)
  change (λₗ (U.toFunctor.obj m)).inv ≫ μₗ U.toFunctor (𝟙_ C) m =
    (𝟙 _ ≫ 𝟙 _) ≫ U.toFunctor.map (λₗ m).inv
  simp

/-- The tensor isomorphism is compatible with the half-braidings. -/
theorem alphaTensorIso_comm (X Y : C) (U : ModuleEnd k C M) :
    ((alphaTensorIso k M X Y).hom ▷ U) ≫ ((alphaCenterObj k C M (X ⊗ Y)).2.β U).hom =
      ((alphaCenterObj k C M X ⊗ alphaCenterObj k C M Y).2.β U).hom ≫
        (U ◁ (alphaTensorIso k M X Y).hom) := by
  refine ModuleEnd.hom_ext (fun m => ?_)
  change (αₗ X Y (U.toFunctor.obj m)).inv ≫ μₗ U.toFunctor (X ⊗ Y) m =
    (𝟙 _ ≫ X ⊴ₗ μₗ U.toFunctor Y m ≫ 𝟙 _ ≫ μₗ U.toFunctor X (Y ⊙ₗ m) ≫ 𝟙 _) ≫
      U.toFunctor.map (αₗ X Y m).inv
  simp

variable (C M) in
/-- The unit isomorphism of alpha-induction, in the Drinfeld centre. -/
noncomputable def alphaInductionUnitIso :
    𝟙_ (Center (ModuleEnd k C M)) ≅ alphaCenterObj k C M (𝟙_ C) :=
  haveI : IsIso (Center.Hom.f (X := 𝟙_ (Center (ModuleEnd k C M)))
      (Y := alphaCenterObj k C M (𝟙_ C)) ⟨(alphaUnitIso k).hom, alphaUnitIso_comm k⟩) :=
    inferInstanceAs (IsIso (alphaUnitIso k (C := C) (M := M)).hom)
  Center.isoMk ⟨(alphaUnitIso k).hom, alphaUnitIso_comm k⟩

variable (M) in
/-- The tensor isomorphism of alpha-induction, in the Drinfeld centre. -/
noncomputable def alphaInductionTensorIso (X Y : C) :
    alphaCenterObj k C M X ⊗ alphaCenterObj k C M Y ≅ alphaCenterObj k C M (X ⊗ Y) :=
  haveI : IsIso (Center.Hom.f (X := alphaCenterObj k C M X ⊗ alphaCenterObj k C M Y)
      (Y := alphaCenterObj k C M (X ⊗ Y))
      ⟨(alphaTensorIso k M X Y).hom, alphaTensorIso_comm k X Y⟩) :=
    inferInstanceAs (IsIso (alphaTensorIso k M X Y).hom)
  Center.isoMk ⟨(alphaTensorIso k M X Y).hom, alphaTensorIso_comm k X Y⟩

/-- The morphism of the dual category under the unit isomorphism in the centre. -/
@[simp]
theorem alphaInductionUnitIso_hom_f :
    (alphaInductionUnitIso k C M).hom.f = (alphaUnitIso k).hom := rfl

/-- The morphism of the dual category under the tensor isomorphism in the centre. -/
@[simp]
theorem alphaInductionTensorIso_hom_f (X Y : C) :
    (alphaInductionTensorIso k M X Y).hom.f = (alphaTensorIso k M X Y).hom := rfl

variable (C M) in
/-- The monoidal structure of alpha-induction. -/
noncomputable def alphaInductionCoreMonoidal : (alphaInduction k C M).CoreMonoidal where
  εIso := alphaInductionUnitIso k C M
  μIso X Y := alphaInductionTensorIso k M X Y
  μIso_hom_natural_left {X Y} f X' := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change f ⊵ₗ (X' ⊙ₗ m) ≫ (αₗ Y X' m).inv = (αₗ X X' m).inv ≫ (f ▷ X') ⊵ₗ m
    simp
  μIso_hom_natural_right {X Y} X' f := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change X' ⊴ₗ (f ⊵ₗ m) ≫ (αₗ X' Y m).inv = (αₗ X' X m).inv ≫ (X' ◁ f) ⊵ₗ m
    simp
  associativity X Y Z := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change (αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m =
      𝟙 _ ≫ X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv
    simp [associator_hom_actionHomLeft]
  left_unitality X := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change 𝟙 (X ⊙ₗ m) = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv ≫ (λ_ X).hom ⊵ₗ m
    simp
  right_unitality X := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change 𝟙 (X ⊙ₗ m) = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv ≫ (ρ_ X).hom ⊵ₗ m
    simp

/-- Alpha-induction is a monoidal functor. -/
noncomputable instance : (alphaInduction k C M).Monoidal :=
  (alphaInductionCoreMonoidal k C M).toMonoidal

/-- Alpha-induction is a braided functor to the Drinfeld centre of the dual category. -/
noncomputable instance : (alphaInduction k C M).Braided where
  braided X Y := by
    refine Center.ext _ _ (ModuleEnd.hom_ext (fun m => ?_))
    change (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m = (braidAction X Y m).hom ≫ (αₗ Y X m).inv
    simp [braidAction_hom]

/-- Alpha-induction followed by the forgetful functor of the Drinfeld centre is additive. -/
instance : (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)).Additive where
  map_add {X Y} {f g} := by
    refine ModuleEnd.hom_ext (fun m => ?_)
    change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
    exact ActionLinear.add_actionHomLeft (k := k) f g m

/-- Alpha-induction followed by the forgetful functor of the Drinfeld centre is linear. -/
instance : (alphaInduction k C M ⋙ Center.forget (ModuleEnd k C M)).Linear k where
  map_smul {X Y} f r := by
    refine ModuleEnd.hom_ext (fun m => ?_)
    change (r • f) ⊵ₗ m = r • f ⊵ₗ m
    exact ActionLinear.smul_actionHomLeft r f m

/-- The components of alpha-induction of a morphism `f` are `f ⊵ₗ m`. -/
theorem alphaInduction_map_app {X Y : C} (f : X ⟶ Y) (m : M) :
    (ModuleEnd.natTrans ((alphaInduction k C M).map f).f).app m = f ⊵ₗ m := rfl

end AlphaInduction

end TensorCat

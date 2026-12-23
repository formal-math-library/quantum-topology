/-
The Drinfeld centre of a monoidal category acts on every module category by module
endofunctors.
-/
import Canon.Lemmas.TensorCat.AlphaInduction

/-!
# Central objects act by module endofunctors

Let `C` be a monoidal category acting on a category `M`. For an object `Z` of the Drinfeld
centre of `C`, with half-braiding `β c : Z ⊗ c ≅ c ⊗ Z`, the functor `Z ⊙ₗ - : M ⥤ M` is a
`C`-module functor through the half-braiding,
`c ⊙ₗ Z ⊙ₗ m ≅ (c ⊗ Z) ⊙ₗ m ≅ (Z ⊗ c) ⊙ₗ m ≅ Z ⊙ₗ c ⊙ₗ m`. This is the functor from the centre
of `C` to the dual category of `M`; for a braided category `C` and the central objects given
by the braiding it is alpha-induction (`Canon.Lemmas.TensorCat.AlphaInduction`).

## Main declarations

* `TensorCat.centerAction`: the isomorphism `c ⊙ₗ Z ⊙ₗ m ≅ Z ⊙ₗ c ⊙ₗ m` of the half-braiding.
* `TensorCat.centerObj`: the module endofunctor `Z ⊙ₗ -` of a central object `Z`.
* `TensorCat.centerMap`: the morphism of module endofunctors of a morphism of the centre.
* `TensorCat.centerUnitIso`, `TensorCat.centerTensorIso`: the unit of the centre goes to the
  unit of the dual category and tensor products go to composites.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section HalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The half-braiding of a central object with the unit object is given by the unit
constraints. -/
theorem Center.β_unit_hom (Z : Center C) :
    (Z.2.β (𝟙_ C)).hom = (ρ_ Z.1).hom ≫ (λ_ Z.1).inv := by
  have h := congrArg Center.Hom.f (braiding_tensorUnit_right Z)
  rw [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h
  exact h

/-- The isomorphism `c ⊙ₗ Z ⊙ₗ m ≅ Z ⊙ₗ c ⊙ₗ m` given by the half-braiding of a central
object `Z`. -/
def centerAction (Z : Center C) (c : C) (m : M) : c ⊙ₗ Z.1 ⊙ₗ m ≅ Z.1 ⊙ₗ c ⊙ₗ m where
  hom := (αₗ c Z.1 m).inv ≫ (Z.2.β c).inv ⊵ₗ m ≫ (αₗ Z.1 c m).hom
  inv := (αₗ Z.1 c m).inv ≫ (Z.2.β c).hom ⊵ₗ m ≫ (αₗ c Z.1 m).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The isomorphism of the half-braiding, unfolded. -/
theorem centerAction_hom (Z : Center C) (c : C) (m : M) :
    (centerAction Z c m).hom =
      (αₗ c Z.1 m).inv ≫ (Z.2.β c).inv ⊵ₗ m ≫ (αₗ Z.1 c m).hom := rfl

/-- The inverse of the isomorphism of the half-braiding, unfolded. -/
theorem centerAction_inv (Z : Center C) (c : C) (m : M) :
    (centerAction Z c m).inv =
      (αₗ Z.1 c m).inv ≫ (Z.2.β c).hom ⊵ₗ m ≫ (αₗ c Z.1 m).hom := rfl

/-- The isomorphism of the half-braiding is natural in the object that is moved past. -/
theorem centerAction_naturality_left (Z : Center C) {c c' : C} (f : c ⟶ c') (m : M) :
    f ⊵ₗ (Z.1 ⊙ₗ m) ≫ (centerAction Z c' m).hom =
      (centerAction Z c m).hom ≫ Z.1 ⊴ₗ (f ⊵ₗ m) := by
  have hβ : (f ▷ Z.1) ≫ (Z.2.β c').inv = (Z.2.β c).inv ≫ (Z.1 ◁ f) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Z.2.naturality]
  rw [centerAction_hom, centerAction_hom, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, hβ, comp_actionHomLeft_assoc, whiskerLeft_actionHomLeft]
  simp

/-- The isomorphism of the half-braiding is natural in the object of the module category. -/
theorem centerAction_naturality_right (Z : Center C) (c : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ (Z.1 ⊴ₗ f) ≫ (centerAction Z c m').hom =
      (centerAction Z c m).hom ≫ Z.1 ⊴ₗ (c ⊴ₗ f) := by
  have h1 : c ⊴ₗ Z.1 ⊴ₗ f ≫ (αₗ c Z.1 m').inv = (αₗ c Z.1 m).inv ≫ (c ⊗ Z.1) ⊴ₗ f := by simp
  have h2 : (αₗ Z.1 c m).hom ≫ Z.1 ⊴ₗ c ⊴ₗ f = (Z.1 ⊗ c) ⊴ₗ f ≫ (αₗ Z.1 c m').hom := by simp
  rw [centerAction_hom, centerAction_hom, reassoc_of% h1, Category.assoc, Category.assoc, h2,
    ← action_exchange_assoc]

/-- The isomorphism of the half-braiding for a tensor product `c ⊗ c'`. -/
theorem centerAction_associativity (Z : Center C) (c c' : C) (m : M) :
    (centerAction Z (c ⊗ c') m).hom ≫ Z.1 ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (Z.1 ⊙ₗ m)).hom ≫ c ⊴ₗ (centerAction Z c' m).hom ≫
        (centerAction Z c (c' ⊙ₗ m)).hom := by
  have hβ : (Z.2.β (c ⊗ c')).inv = (α_ c c' Z.1).hom ≫ c ◁ (Z.2.β c').inv ≫
      (α_ c Z.1 c').inv ≫ (Z.2.β c).inv ▷ c' ≫ (α_ Z.1 c c').hom := by
    rw [← cancel_epi (Z.2.β (c ⊗ c')).hom, Iso.hom_inv_id, Z.2.monoidal]
    simp
  simp [centerAction_hom, hβ, associator_hom_actionHomLeft, associator_inv_actionHomLeft]

/-- The isomorphism of the half-braiding for the unit object is the unit constraint. -/
theorem centerAction_unitality (Z : Center C) (m : M) :
    (λₗ (Z.1 ⊙ₗ m)).hom = (centerAction Z (𝟙_ C) m).hom ≫ Z.1 ⊴ₗ (λₗ m).hom := by
  have hβ : (Z.2.β (𝟙_ C)).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv := by
    rw [← cancel_epi (Z.2.β (𝟙_ C)).hom, Iso.hom_inv_id, Center.β_unit_hom]
    simp
  simp [centerAction_hom, hβ, rightUnitor_inv_actionHomLeft]

/-- The isomorphism of the half-braiding is natural in the central object. -/
theorem centerAction_naturality_middle (c : C) {Z Z' : Center C} (f : Z ⟶ Z') (m : M) :
    c ⊴ₗ (f.f ⊵ₗ m) ≫ (centerAction Z' c m).hom =
      (centerAction Z c m).hom ≫ f.f ⊵ₗ (c ⊙ₗ m) := by
  have hβ : (c ◁ f.f) ≫ (Z'.2.β c).inv = (Z.2.β c).inv ≫ (f.f ▷ c) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, f.comm]
  have h1 : c ⊴ₗ f.f ⊵ₗ m ≫ (αₗ c Z'.1 m).inv = (αₗ c Z.1 m).inv ≫ (c ◁ f.f) ⊵ₗ m := by simp
  rw [centerAction_hom, centerAction_hom, reassoc_of% h1, ← comp_actionHomLeft_assoc,
    hβ, comp_actionHomLeft_assoc, actionHomLeft_action]
  simp

end HalfBraiding

section CenterObj

variable (k : Type w) [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The module structure on the functor `Z ⊙ₗ -` given by the half-braiding of `Z`. -/
@[instance_reducible]
def centerLeftLinear (Z : Center C) : (actionLeft M Z.1).LeftLinear C :=
  leftLinearOfIso (actionLeft M Z.1) (fun c m => centerAction Z c m)
    (fun f m => centerAction_naturality_left Z f m)
    (fun c _ _ f => centerAction_naturality_right Z c f)
    (fun c c' m => centerAction_associativity Z c c' m)
    (fun m => centerAction_unitality Z m)

/-- The module endofunctor `Z ⊙ₗ -` of a module category, for a central object `Z`. -/
def centerObj (Z : Center C) : ModuleEnd k C M where
  toFunctor := actionLeft M Z.1
  additive := ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) Z.1 f g⟩
  linear := ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r Z.1 f⟩
  preservesFiniteColimits := inferInstance
  leftLinear := centerLeftLinear M Z

variable {M}

/-- The module endofunctor of `Z` sends `m` to `Z ⊙ₗ m`. -/
@[simp]
theorem centerObj_toFunctor_obj (Z : Center C) (m : M) :
    (centerObj k M Z).toFunctor.obj m = Z.1 ⊙ₗ m := rfl

/-- The module endofunctor of `Z` sends `f` to `Z ⊴ₗ f`. -/
@[simp]
theorem centerObj_toFunctor_map (Z : Center C) {m m' : M} (f : m ⟶ m') :
    (centerObj k M Z).toFunctor.map f = Z.1 ⊴ₗ f := rfl

/-- The inverse module structure of `Z ⊙ₗ -` is the inverse isomorphism of the
half-braiding. -/
theorem δₗ_centerObj (Z : Center C) (c : C) (m : M) :
    δₗ (centerObj k M Z).toFunctor c m = (centerAction Z c m).inv := rfl

variable (M) in
/-- The morphism of module endofunctors `Z ⊙ₗ - ⟶ Z' ⊙ₗ -` given by a morphism `Z ⟶ Z'` of
the centre. -/
def centerMap {Z Z' : Center C} (f : Z ⟶ Z') : centerObj k M Z ⟶ centerObj k M Z' :=
  ⟨(curriedAction C M).map f.f, fun c m => by
    change (centerAction Z c m).inv ≫ c ⊴ₗ (f.f ⊵ₗ m) =
      f.f ⊵ₗ (c ⊙ₗ m) ≫ (centerAction Z' c m).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact centerAction_naturality_middle c f m⟩

/-- The components of the morphism of module endofunctors given by `f` are `f ⊵ₗ m`. -/
@[simp]
theorem natTrans_centerMap_app {Z Z' : Center C} (f : Z ⟶ Z') (m : M) :
    (ModuleEnd.natTrans (centerMap k M f)).app m = f.f ⊵ₗ m := rfl

variable (M) in
/-- The unit of the dual category is isomorphic to the module endofunctor of the unit of the
centre, by the unit constraint of the action. -/
noncomputable def centerUnitIso : 𝟙_ (ModuleEnd k C M) ≅ centerObj k M (𝟙_ (Center C)) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (λₗ m).symm) (fun {m m'} f => by
      change f ≫ (λₗ m').inv = (λₗ m).inv ≫ 𝟙_ C ⊴ₗ f
      exact (actionUnitIso_inv_naturality f).symm)) (fun c m => by
    change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ (λₗ m).inv =
      (λₗ (c ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) c m).inv ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ⊵ₗ m ≫
        (αₗ c (𝟙_ C) m).hom
    simp [rightUnitor_inv_actionHomLeft])

/-- The components of the unit isomorphism are the inverse unit constraints. -/
@[simp]
theorem natTrans_centerUnitIso_hom_app (m : M) :
    (ModuleEnd.natTrans (centerUnitIso k (C := C) M).hom).app m = (λₗ m).inv := rfl

/-- The components of the inverse unit isomorphism are the unit constraints. -/
@[simp]
theorem natTrans_centerUnitIso_inv_app (m : M) :
    (ModuleEnd.natTrans (centerUnitIso k (C := C) M).inv).app m = (λₗ m).hom := rfl

variable (M) in
/-- The composite of `Z ⊙ₗ -` and `Z' ⊙ₗ -` is isomorphic to `(Z ⊗ Z') ⊙ₗ -`, by the
associativity constraint of the action. -/
noncomputable def centerTensorIso (Z Z' : Center C) :
    centerObj k M Z ⊗ centerObj k M Z' ≅ centerObj k M (Z ⊗ Z') :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (αₗ Z.1 Z'.1 m).symm) (fun {m m'} f => by
      change Z.1 ⊴ₗ Z'.1 ⊴ₗ f ≫ (αₗ Z.1 Z'.1 m').inv = (αₗ Z.1 Z'.1 m).inv ≫ (Z.1 ⊗ Z'.1) ⊴ₗ f
      simp)) (fun c m => by
    change (Z.1 ⊴ₗ (centerAction Z' c m).inv ≫ (centerAction Z c (Z'.1 ⊙ₗ m)).inv) ≫
        c ⊴ₗ (αₗ Z.1 Z'.1 m).inv =
      (αₗ Z.1 Z'.1 (c ⊙ₗ m)).inv ≫ (centerAction (Z ⊗ Z') c m).inv
    simp [centerAction_inv, associator_hom_actionHomLeft, associator_inv_actionHomLeft])

/-- The components of the tensor isomorphism are the inverse associativity constraints. -/
@[simp]
theorem natTrans_centerTensorIso_hom_app (Z Z' : Center C) (m : M) :
    (ModuleEnd.natTrans (centerTensorIso k M Z Z').hom).app m = (αₗ Z.1 Z'.1 m).inv := rfl

/-- The components of the inverse tensor isomorphism are the associativity constraints. -/
@[simp]
theorem natTrans_centerTensorIso_inv_app (Z Z' : Center C) (m : M) :
    (ModuleEnd.natTrans (centerTensorIso k M Z Z').inv).app m = (αₗ Z.1 Z'.1 m).hom := rfl

end CenterObj

end TensorCat

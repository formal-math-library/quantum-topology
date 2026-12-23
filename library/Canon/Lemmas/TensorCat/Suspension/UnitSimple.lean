/-
The identity of the regular module category is a simple module functor.
-/
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.Suspension.UnitObject
import Canon.TensorCat.Suspension

/-!
# The identity of the regular module category is simple

A module functor out of the regular module category is fixed by its value at the unit: the value
at the unit is an equivalence from these module functors to the target category. So the identity
of the regular module category is simple as soon as the unit of `A` is.

## Main results

* `TensorCat.Suspension.evalOne`: the value at the unit, with
  `TensorCat.Suspension.isEquivalence_evalOne`.
* `TensorCat.Suspension.simple_id_regular`: the identity is simple.
* `TensorCat.Suspension.simple_id_regular_mop`: the case of the monoidal opposite of a fusion
  category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

open scoped MonoidalRightAction

open Functor.OplaxRightLinear

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] {T : CategoryTheory.SemisimpleModuleCat.{v, u} k A}

variable (T) in
/-- The value at the unit of the module functors out of the regular module category. -/
@[simps]
def evalOne : (regular k A ⟶ T) ⥤ T.carrier where
  obj F := F.functor.obj (𝟙_ A)
  map η := η.1.app (𝟙_ A)

/-- A value of a module functor out of the regular module category, in terms of the one at the
unit. -/
def valueIso (F : regular k A ⟶ T) (a : A) :
    F.functor.obj a ≅ F.functor.obj (𝟙_ A) ⊙ᵣ a :=
  F.functor.mapIso (λ_ a).symm ≪≫ lineator F (𝟙_ A : A) a

theorem valueIso_hom (F : regular k A ⟶ T) (a : A) :
    (valueIso F a).hom = F.functor.map (λ_ a).inv ≫ δᵣ F.functor (𝟙_ A : A) a := rfl

/-- The comparison with the value at the unit is natural. -/
theorem valueIso_natural (F : regular k A ⟶ T) {a b : A} (f : a ⟶ b) :
    F.functor.map f ≫ (valueIso F b).hom =
      (valueIso F a).hom ≫ F.functor.obj (𝟙_ A) ⊴ᵣ f := by
  have h : F.functor.map (𝟙_ A ◁ f) ≫ δᵣ F.functor (𝟙_ A : A) b =
      δᵣ F.functor (𝟙_ A : A) a ≫ F.functor.obj (𝟙_ A) ⊴ᵣ f :=
    δᵣ_naturality_right F.functor (𝟙_ A : A) f
  rw [valueIso_hom, valueIso_hom, Category.assoc, ← h, ← F.functor.map_comp_assoc,
    ← F.functor.map_comp_assoc]
  simp

/-- The comparison with the value at the unit and the action. -/
theorem valueIso_tensor (F : regular k A ⟶ T) (a c : A) :
    (valueIso F (a ⊗ c)).hom ≫ (αᵣ (F.functor.obj (𝟙_ A)) a c).hom =
      δᵣ F.functor (a : A) c ≫ (valueIso F a).hom ⊵ᵣ c := by
  have h : δᵣ F.functor (𝟙_ A : A) (a ⊗ c) ≫ (αᵣ (F.functor.obj (𝟙_ A)) a c).hom =
      F.functor.map (α_ (𝟙_ A) a c).inv ≫ δᵣ F.functor (𝟙_ A ⊗ a : A) c ≫
        δᵣ F.functor (𝟙_ A : A) a ⊵ᵣ c :=
    δᵣ_associativity F.functor (𝟙_ A : A) a c
  have h' : F.functor.map ((λ_ a).inv ▷ c) ≫ δᵣ F.functor (𝟙_ A ⊗ a : A) c =
      δᵣ F.functor (a : A) c ≫ F.functor.map (λ_ a).inv ⊵ᵣ c :=
    δᵣ_naturality_left F.functor (λ_ a).inv c
  rw [valueIso_hom, valueIso_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc, h,
    ← reassoc_of% h', ← F.functor.map_comp_assoc]
  simp

/-- A transformation in terms of its component at the unit. -/
theorem app_valueIso {F G : regular k A ⟶ T} (η : F ⟶ G) (a : A) :
    η.1.app a ≫ (valueIso G a).hom = (valueIso F a).hom ≫ η.1.app (𝟙_ A) ⊵ᵣ a := by
  have h : η.1.app (𝟙_ A ⊗ a) ≫ δᵣ G.functor (𝟙_ A : A) a =
      δᵣ F.functor (𝟙_ A : A) a ≫ η.1.app (𝟙_ A) ⊵ᵣ a :=
    app_act η (𝟙_ A : A) a
  rw [valueIso_hom, valueIso_hom, ← η.1.naturality_assoc, h, Category.assoc]

/-- The comparison at the unit itself is the unit of the action. -/
theorem valueIso_one (F : regular k A ⟶ T) :
    (valueIso F (𝟙_ A)).hom ≫ (ρᵣ (F.functor.obj (𝟙_ A))).hom = 𝟙 _ := by
  have h : δᵣ F.functor (𝟙_ A : A) (𝟙_ A) ≫ (ρᵣ (F.functor.obj (𝟙_ A))).hom =
      F.functor.map (ρ_ (𝟙_ A)).hom :=
    δᵣ_unitality_hom F.functor (𝟙_ A : A)
  rw [valueIso_hom, Category.assoc, h, ← F.functor.map_comp, ← unitors_equal, Iso.inv_hom_id,
    F.functor.map_id]

instance : (evalOne T).Faithful where
  map_injective {F G η θ} h := Subtype.ext (NatTrans.ext (funext fun a => by
    have h' : η.1.app (𝟙_ A) = θ.1.app (𝟙_ A) := h
    rw [← cancel_mono (valueIso G a).hom, app_valueIso, app_valueIso, h']))

instance : (evalOne T).Full where
  map_surjective {F G} g := by
    change F.functor.obj (𝟙_ A) ⟶ G.functor.obj (𝟙_ A) at g
    refine ⟨hom₂Mk
      { app := fun a => (valueIso F a).hom ≫ g ⊵ᵣ a ≫ (valueIso G a).inv
        naturality := fun a b f => by
          rw [← cancel_mono (valueIso G b).hom, reassoc_of% valueIso_natural F f]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, valueIso_natural G f,
            Iso.inv_hom_id_assoc, action_exchange] }
      fun (a : A) c => ?_, ?_⟩
    · change ((valueIso F (a ⊗ c)).hom ≫ g ⊵ᵣ (a ⊗ c) ≫ (valueIso G (a ⊗ c)).inv) ≫
          δᵣ G.functor (a : A) c =
        δᵣ F.functor (a : A) c ≫ ((valueIso F a).hom ≫ g ⊵ᵣ a ≫ (valueIso G a).inv) ⊵ᵣ c
      rw [← cancel_mono ((valueIso G a).hom ⊵ᵣ c)]
      simp only [Category.assoc, ← valueIso_tensor G, Iso.inv_hom_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% valueIso_tensor F a c]
      rw [actionHomLeft_tensor]
      simp
    · change (valueIso F (𝟙_ A)).hom ≫ g ⊵ᵣ 𝟙_ A ≫ (valueIso G (𝟙_ A)).inv = g
      have hG : (valueIso G (𝟙_ A)).inv = (ρᵣ (G.functor.obj (𝟙_ A))).hom := by
        rw [← cancel_epi (valueIso G (𝟙_ A)).hom, Iso.hom_inv_id, valueIso_one]
      rw [hG, ← actionUnitIso_hom_naturality, reassoc_of% valueIso_one F]

variable [BraidedCategory A]

instance : (evalOne T).EssSurj where
  mem_essImage t := ⟨Multi.toHom ((rightAct T).right t), ⟨ρᵣ t⟩⟩

variable (T) in
/-- The value at the unit is an equivalence. -/
theorem isEquivalence_evalOne : (evalOne T).IsEquivalence where

/-- The value at the unit preserves zero transformations. -/
instance : (evalOne T).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable (k A) in
/-- **The identity of the regular module category is simple when the unit is.** -/
theorem simple_id_regular [Simple (𝟙_ A)] : Simple (𝟙 (regular k A) : regular k A ⟶ regular k A) :=
  have := isEquivalence_evalOne (regular k A)
  have : Simple ((evalOne (regular k A)).obj (𝟙 (regular k A))) := ‹Simple (𝟙_ A)›
  Functor.simple_of_simple_obj (evalOne (regular k A)) _

section Mop

omit [IsFiniteAbelian k A] [IsSemisimple A]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B]

variable (k B) in
omit [MonoidalPreadditive B] [MonoidalLinear k B] in
/-- The unit of the monoidal opposite of a fusion category is simple. -/
theorem simple_tensorUnit_mop [TensorCat.IsFusion k B] : Simple (𝟙_ Bᴹᵒᵖ) := by
  have : (unmopFunctor B).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : (unmopFunctor B).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv B).isEquivalence_functor
  have : Simple ((unmopFunctor B).obj (𝟙_ Bᴹᵒᵖ)) := IsFusion.simple_unit k B
  exact Functor.simple_of_simple_obj (unmopFunctor B) _

variable (k B) in
/-- The identity of the regular module category over the monoidal opposite of a braided fusion
category is simple. -/
theorem simple_id_regular_mop [BraidedCategory B] [TensorCat.IsFusion k B] [IsFiniteAbelian k Bᴹᵒᵖ]
    [IsSemisimple Bᴹᵒᵖ] : Simple (𝟙 (regular k Bᴹᵒᵖ) : regular k Bᴹᵒᵖ ⟶ regular k Bᴹᵒᵖ) :=
  have := simple_tensorUnit_mop k B
  simple_id_regular k Bᴹᵒᵖ

end Mop

end TensorCat.Suspension

end

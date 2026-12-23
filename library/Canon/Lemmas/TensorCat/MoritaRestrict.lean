/-
Restriction of module categories and of their dual categories along a monoidal functor.
-/
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Restricting a module category along a monoidal functor

A monoidal functor `F : C' ⥤ C` turns a category `M` on which `C` acts into one on which `C'`
acts, by `c ⊙ₗ m = F.obj c ⊙ₗ m`; the result is the type synonym `TensorCat.RestrictAlong F M`.

* `TensorCat.RestrictAlong.restrictFunctor k M F`: a module endofunctor over `C` is one over
  `C'`; this is a faithful functor between the categories of module endofunctors, full when
  `F` is essentially surjective.
* `TensorCat.RestrictAlong.extendLeftLinear`: for an equivalence `e : C' ≌ C` with monoidal
  functor, a `C'`-module structure on an endofunctor extends to a `C`-module structure, by
  conjugating with the counit; so the restriction functor is then essentially surjective.
* `TensorCat.RestrictAlong.restrictFunctorMop k M F`: restriction between the monoidal
  opposites, a monoidal functor with identity structure isomorphisms, and an equivalence when
  `F` is the functor of a monoidal equivalence.
* `TensorCat.RestrictAlong.isModuleCategory`, `TensorCat.RestrictAlong.isExactModuleCategory`:
  restriction along an exact linear monoidal functor keeps module categories, and exact ones
  when the functor preserves projective objects.
* `TensorCat.isTensorEquivalent_mop_moduleEnd_restrictAlong`: along a tensor equivalence the
  dual categories of `M` over `C` and over `C'` are tensor equivalent.
* `TensorCat.exists_isExactModuleCategory_of_isTensorEquivalent`: if `D` is tensor equivalent
  to the opposite of the dual category of an exact `C`-module category and `C'` is tensor
  equivalent to `C`, the same holds for some exact `C'`-module category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section Counit

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C] (e : C' ≌ C)

/-- The counit of an equivalence at an object, as an isomorphism `F (E c) ≅ c`. -/
def counitAt (c : C) : e.functor.obj (e.inverse.obj c) ≅ c := e.counitIso.app c

@[reassoc]
theorem counitAt_hom_naturality {c d : C} (f : c ⟶ d) :
    e.functor.map (e.inverse.map f) ≫ (counitAt e d).hom = (counitAt e c).hom ≫ f :=
  e.counit.naturality f

@[reassoc]
theorem counitAt_inv_naturality {c d : C} (f : c ⟶ d) :
    f ≫ (counitAt e d).inv = (counitAt e c).inv ≫ e.functor.map (e.inverse.map f) :=
  e.counitInv.naturality f

/-- The unit of an equivalence at an object, as an isomorphism `x ≅ E (F x)`. -/
def unitAt (x : C') : x ≅ e.inverse.obj (e.functor.obj x) := e.unitIso.app x

theorem counitAt_hom_functor (x : C') :
    (counitAt e (e.functor.obj x)).hom = e.functor.map (unitAt e x).inv :=
  e.counit_app_functor x

theorem counitAt_inv_functor (x : C') :
    (counitAt e (e.functor.obj x)).inv = e.functor.map (unitAt e x).hom :=
  e.counitInv_app_functor x

variable [MonoidalCategory C'] [MonoidalCategory C]
  [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem counitAt_hom_tensor (c d : C) :
    (counitAt e (c ⊗ d)).hom = e.functor.map (δ e.inverse c d) ≫
      δ e.functor (e.inverse.obj c) (e.inverse.obj d) ≫
        ((counitAt e c).hom ⊗ₘ (counitAt e d).hom) := by
  have h := e.functor_map_μ_inverse_comp_counit_app_tensor c d
  change e.functor.map (μ e.inverse c d) ≫ (counitAt e (c ⊗ d)).hom =
    δ e.functor _ _ ≫ ((counitAt e c).hom ⊗ₘ (counitAt e d).hom) at h
  rw [← h, ← e.functor.map_comp_assoc, Functor.Monoidal.δ_μ, e.functor.map_id,
    Category.id_comp]

theorem counitAt_inv_tensor (c d : C) :
    (counitAt e (c ⊗ d)).inv = ((counitAt e c).inv ⊗ₘ (counitAt e d).inv) ≫
      μ e.functor (e.inverse.obj c) (e.inverse.obj d) ≫ e.functor.map (μ e.inverse c d) := by
  rw [← cancel_epi (counitAt e (c ⊗ d)).hom, Iso.hom_inv_id, counitAt_hom_tensor]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id,
    id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ_assoc, ← e.functor.map_comp,
    Functor.Monoidal.δ_μ, e.functor.map_id]

theorem counitAt_hom_unit :
    (counitAt e (𝟙_ C)).hom = e.functor.map (η e.inverse) ≫ η e.functor :=
  (e.map_η_comp_η).symm

theorem counitAt_inv_unit :
    (counitAt e (𝟙_ C)).inv = ε e.functor ≫ e.functor.map (ε e.inverse) := by
  rw [← cancel_epi (counitAt e (𝟙_ C)).hom, Iso.hom_inv_id, counitAt_hom_unit]
  simp only [Category.assoc]
  rw [Functor.Monoidal.η_ε_assoc, ← e.functor.map_comp, Functor.Monoidal.η_ε,
    e.functor.map_id]

end Counit

/-- The category `M`, on which a monoidal category `C` acts, regarded as a category on which
`C'` acts through a monoidal functor `F : C' ⥤ C`. -/
@[nolint unusedArguments]
def RestrictAlong {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C]
    (_F : C' ⥤ C) (M : Type u₃) : Type u₃ := M

namespace RestrictAlong

section Synonym

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} {M : Type u₃} [Category.{v₃} M]

instance category : Category.{v₃} (RestrictAlong F M) := inferInstanceAs (Category.{v₃} M)

/-- The action of `C` on `M`, on the synonym. It is an instance in this file only: elsewhere
the synonym carries the action of `C'` alone. -/
@[instance_reducible]
def action [MonoidalLeftAction C M] : MonoidalLeftAction C (RestrictAlong F M) :=
  inferInstanceAs (MonoidalLeftAction C M)

end Synonym

attribute [local instance] action

section Action

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]

attribute [local instance] endofunctorMonoidalCategory in
/-- The action of `C'` on `M` through `F`: `c ⊙ₗ m = F.obj c ⊙ₗ m`. -/
instance restrictAction : MonoidalLeftAction C' (RestrictAlong F M) :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop C (RestrictAlong F M))

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (c d : C') (m : RestrictAlong F M)

theorem actionObj_eq : c ⊙ₗ m = F.obj c ⊙ₗ m := rfl

theorem actionHomLeft_eq {c d : C'} (f : c ⟶ d) (m : RestrictAlong F M) :
    f ⊵ₗ m = F.map f ⊵ₗ m := rfl

theorem actionHomRight_eq (c : C') {m m' : RestrictAlong F M} (f : m ⟶ m') :
    c ⊴ₗ f = F.obj c ⊴ₗ f := rfl

theorem actionAssocIso_hom_eq :
    (αₗ c d m).hom = δ F c d ⊵ₗ m ≫ (αₗ (F.obj c) (F.obj d) m).hom := rfl

theorem actionUnitIso_hom_eq : (λₗ[C'] m).hom = η F ⊵ₗ m ≫ (λₗ[C] m).hom := rfl

theorem actionUnitIso_inv_eq : (λₗ[C'] m).inv = (λₗ[C] m).inv ≫ ε F ⊵ₗ m := rfl

end Action

section LeftLinear

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- A `C`-module structure on a functor restricts to a `C'`-module structure. -/
@[instance_reducible]
def restrictLeftLinear (G : RestrictAlong F M ⥤ RestrictAlong F M) [G.LeftLinear C] :
    G.LeftLinear C' where
  μₗ c m := μₗ G (F.obj c) m
  δₗ c m := δₗ G (F.obj c) m
  μₗ_naturality_left f m := μₗ_naturality_left G (F.map f) m
  μₗ_naturality_right c _ _ f := μₗ_naturality_right G (F.obj c) f
  μₗ_associativity c d m := by
    dsimp only [actionAssocIso_hom_eq, actionObj_eq, actionHomRight_eq]
    rw [G.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
  μₗ_unitality m := by
    dsimp only [actionUnitIso_hom_eq, actionObj_eq]
    rw [G.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
  δₗ_naturality_left f m := δₗ_naturality_left G (F.map f) m
  δₗ_naturality_right c _ _ f := δₗ_naturality_right G (F.obj c) f
  δₗ_associativity c d m := by
    dsimp only [actionAssocIso_hom_eq, actionObj_eq, actionHomRight_eq]
    rw [G.map_comp, Category.assoc, ← δₗ_naturality_left_assoc, δₗ_associativity]
  δₗ_unitality_inv m := by
    dsimp only [actionUnitIso_inv_eq, actionObj_eq]
    rw [G.map_comp, Category.assoc, δₗ_naturality_left, ← δₗ_unitality_inv_assoc]
  μₗ_comp_δₗ c m := μₗ_comp_δₗ G (F.obj c) m
  δₗ_comp_μₗ c m := δₗ_comp_μₗ G (F.obj c) m

variable (G : RestrictAlong F M ⥤ RestrictAlong F M) [G.LeftLinear C']

/-- The structure morphism of a `C'`-module structure, with source and target written with
the action of `C`. -/
def μr (x : C') (m : RestrictAlong F M) :
    F.obj x ⊙ₗ G.obj m ⟶ G.obj (F.obj x ⊙ₗ m) := μₗ G x m

/-- The inverse structure morphism of a `C'`-module structure, with source and target written
with the action of `C`. -/
def δr (x : C') (m : RestrictAlong F M) :
    G.obj (F.obj x ⊙ₗ m) ⟶ F.obj x ⊙ₗ G.obj m := δₗ G x m

@[reassoc]
theorem μr_naturality_left {x y : C'} (g : x ⟶ y) (m : RestrictAlong F M) :
    F.map g ⊵ₗ G.obj m ≫ μr G y m = μr G x m ≫ G.map (F.map g ⊵ₗ m) :=
  μₗ_naturality_left G g m

@[reassoc]
theorem μr_naturality_right (x : C') {m m' : RestrictAlong F M} (f : m ⟶ m') :
    F.obj x ⊴ₗ G.map f ≫ μr G x m' = μr G x m ≫ G.map (F.obj x ⊴ₗ f) :=
  μₗ_naturality_right G x f

@[reassoc]
theorem μr_associativity (x y : C') (m : RestrictAlong F M) :
    μr G (x ⊗ y) m ≫ G.map (δ F x y ⊵ₗ m ≫ (αₗ (F.obj x) (F.obj y) m).hom) =
      (δ F x y ⊵ₗ G.obj m ≫ (αₗ (F.obj x) (F.obj y) (G.obj m)).hom) ≫
        F.obj x ⊴ₗ μr G y m ≫ μr G x (F.obj y ⊙ₗ m) :=
  μₗ_associativity G x y m

theorem μr_unitality (m : RestrictAlong F M) :
    η F ⊵ₗ G.obj m ≫ (λₗ[C] (G.obj m)).hom =
      μr G (𝟙_ C') m ≫ G.map (η F ⊵ₗ m ≫ (λₗ[C] m).hom) :=
  μₗ_unitality (C := C') G m

@[reassoc]
theorem δr_naturality_left {x y : C'} (g : x ⟶ y) (m : RestrictAlong F M) :
    G.map (F.map g ⊵ₗ m) ≫ δr G y m = δr G x m ≫ F.map g ⊵ₗ G.obj m :=
  δₗ_naturality_left G g m

@[reassoc (attr := simp)]
theorem μr_comp_δr (x : C') (m : RestrictAlong F M) : μr G x m ≫ δr G x m = 𝟙 _ :=
  μₗ_comp_δₗ G x m

@[reassoc (attr := simp)]
theorem δr_comp_μr (x : C') (m : RestrictAlong F M) : δr G x m ≫ μr G x m = 𝟙 _ :=
  δₗ_comp_μₗ G x m

end LeftLinear

section Extend

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  (e : C' ≌ C) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]
  (G : RestrictAlong e.functor M ⥤ RestrictAlong e.functor M) [G.LeftLinear C']

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The structure morphism of the `C`-module structure that extends a `C'`-module structure
along an equivalence `e : C' ≌ C`: conjugate by the counit `F (E c) ≅ c`. -/
def μe (c : C) (m : RestrictAlong e.functor M) : c ⊙ₗ G.obj m ⟶ G.obj (c ⊙ₗ m) :=
  (counitAt e c).inv ⊵ₗ G.obj m ≫ μr G (e.inverse.obj c) m ≫ G.map ((counitAt e c).hom ⊵ₗ m)

/-- The inverse structure morphism of the extended module structure. -/
def δe (c : C) (m : RestrictAlong e.functor M) : G.obj (c ⊙ₗ m) ⟶ c ⊙ₗ G.obj m :=
  G.map ((counitAt e c).inv ⊵ₗ m) ≫ δr G (e.inverse.obj c) m ≫ (counitAt e c).hom ⊵ₗ G.obj m

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem μe_comp_δe (c : C) (m : RestrictAlong e.functor M) : μe e G c m ≫ δe e G c m = 𝟙 _ := by
  unfold μe δe
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, ← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft, G.map_id,
    Category.id_comp, μr_comp_δr_assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem δe_comp_μe (c : C) (m : RestrictAlong e.functor M) : δe e G c m ≫ μe e G c m = 𝟙 _ := by
  unfold μe δe
  simp only [Category.assoc]
  rw [← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp,
    δr_comp_μr_assoc, ← G.map_comp, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
    G.map_id]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem μe_naturality_left {c d : C} (f : c ⟶ d) (m : RestrictAlong e.functor M) :
    f ⊵ₗ G.obj m ≫ μe e G d m = μe e G c m ≫ G.map (f ⊵ₗ m) := by
  unfold μe
  rw [← comp_actionHomLeft_assoc, counitAt_inv_naturality, comp_actionHomLeft_assoc,
    μr_naturality_left_assoc, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp,
    ← comp_actionHomLeft, ← comp_actionHomLeft, counitAt_hom_naturality]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem μe_naturality_right (c : C) {m m' : RestrictAlong e.functor M} (f : m ⟶ m') :
    c ⊴ₗ G.map f ≫ μe e G c m' = μe e G c m ≫ G.map (c ⊴ₗ f) := by
  unfold μe
  rw [action_exchange_assoc, μr_naturality_right_assoc, Category.assoc, Category.assoc,
    ← G.map_comp, ← G.map_comp, action_exchange]

theorem μe_associativity (c d : C) (m : RestrictAlong e.functor M) :
    μe e G (c ⊗ d) m ≫ G.map (αₗ c d m).hom =
      (αₗ c d (G.obj m)).hom ≫ c ⊴ₗ μe e G d m ≫ μe e G c (d ⊙ₗ m) := by
  have h1 : (counitAt e (c ⊗ d)).inv ⊵ₗ G.obj m ≫ μr G (e.inverse.obj (c ⊗ d)) m =
      ((counitAt e c).inv ⊗ₘ (counitAt e d).inv) ⊵ₗ G.obj m ≫
        μ e.functor (e.inverse.obj c) (e.inverse.obj d) ⊵ₗ G.obj m ≫
          μr G (e.inverse.obj c ⊗ e.inverse.obj d) m ≫
            G.map (e.functor.map (μ e.inverse c d) ⊵ₗ m) := by
    rw [counitAt_inv_tensor, comp_actionHomLeft, comp_actionHomLeft, Category.assoc,
      Category.assoc, μr_naturality_left]
  have h2 : G.map (e.functor.map (μ e.inverse c d) ⊵ₗ m) ≫
      G.map ((counitAt e (c ⊗ d)).hom ⊵ₗ m) ≫ G.map (αₗ c d m).hom =
      G.map (δ e.functor (e.inverse.obj c) (e.inverse.obj d) ⊵ₗ m ≫
        (αₗ (e.functor.obj (e.inverse.obj c)) (e.functor.obj (e.inverse.obj d)) m).hom) ≫
        G.map ((counitAt e c).hom ⊙ₗₘ ((counitAt e d).hom ⊙ₗₘ 𝟙 m)) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp]
    congr 1
    rw [counitAt_hom_tensor]
    simp only [comp_actionHomLeft, Category.assoc]
    rw [← comp_actionHomLeft_assoc, ← e.functor.map_comp, Functor.Monoidal.μ_δ,
      e.functor.map_id, id_actionHomLeft, Category.id_comp]
    congr 1
    have h := actionAssocIso_hom_naturality (counitAt e c).hom (counitAt e d).hom (𝟙 m)
    rw [actionHom_id] at h
    exact h
  have h3 : ((counitAt e c).inv ⊗ₘ (counitAt e d).inv) ⊵ₗ G.obj m ≫
      (αₗ (e.functor.obj (e.inverse.obj c)) (e.functor.obj (e.inverse.obj d)) (G.obj m)).hom =
      (αₗ c d (G.obj m)).hom ≫
        ((counitAt e c).inv ⊙ₗₘ ((counitAt e d).inv ⊙ₗₘ 𝟙 (G.obj m))) := by
    have h := actionAssocIso_hom_naturality (counitAt e c).inv (counitAt e d).inv (𝟙 (G.obj m))
    rw [actionHom_id] at h
    exact h
  have h4 : μ e.functor (e.inverse.obj c) (e.inverse.obj d) ⊵ₗ G.obj m ≫
      δ e.functor (e.inverse.obj c) (e.inverse.obj d) ⊵ₗ G.obj m = 𝟙 _ := by
    rw [← comp_actionHomLeft, Functor.Monoidal.μ_δ, id_actionHomLeft]
  unfold μe
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2, μr_associativity_assoc, reassoc_of% h4, reassoc_of% h3]
  congr 1
  rw [actionHom_def', actionHom_id, actionHom_def', actionHom_id, G.map_comp]
  simp only [actionHomRight_comp, Category.assoc]
  congr 1
  rw [action_exchange_assoc, action_exchange_assoc, μr_naturality_right_assoc]

theorem μe_unitality (m : RestrictAlong e.functor M) :
    (λₗ[C] (G.obj m)).hom = μe e G (𝟙_ C) m ≫ G.map (λₗ[C] m).hom := by
  unfold μe
  rw [counitAt_inv_unit, counitAt_hom_unit]
  simp only [comp_actionHomLeft, Category.assoc, G.map_comp]
  rw [μr_naturality_left_assoc, ← G.map_comp_assoc, ← comp_actionHomLeft, ← e.functor.map_comp,
    Functor.Monoidal.ε_η, e.functor.map_id, id_actionHomLeft, G.map_id, Category.id_comp,
    ← G.map_comp, ← μr_unitality, ← comp_actionHomLeft_assoc, Functor.Monoidal.ε_η,
    id_actionHomLeft, Category.id_comp]

/-- The structure isomorphism of the extended module structure. -/
def μeIso (c : C) (m : RestrictAlong e.functor M) : c ⊙ₗ G.obj m ≅ G.obj (c ⊙ₗ m) where
  hom := μe e G c m
  inv := δe e G c m
  hom_inv_id := μe_comp_δe e G c m
  inv_hom_id := δe_comp_μe e G c m

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem δe_naturality_left {c d : C} (f : c ⟶ d) (m : RestrictAlong e.functor M) :
    G.map (f ⊵ₗ m) ≫ δe e G d m = δe e G c m ≫ f ⊵ₗ G.obj m := by
  rw [← cancel_epi (μeIso e G c m).hom]
  change μe e G c m ≫ G.map (f ⊵ₗ m) ≫ δe e G d m = μe e G c m ≫ δe e G c m ≫ f ⊵ₗ G.obj m
  rw [← μe_naturality_left_assoc, μe_comp_δe, μe_comp_δe_assoc, Category.comp_id]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
@[reassoc]
theorem δe_naturality_right (c : C) {m m' : RestrictAlong e.functor M} (f : m ⟶ m') :
    G.map (c ⊴ₗ f) ≫ δe e G c m' = δe e G c m ≫ c ⊴ₗ G.map f := by
  rw [← cancel_epi (μeIso e G c m).hom]
  change μe e G c m ≫ G.map (c ⊴ₗ f) ≫ δe e G c m' = μe e G c m ≫ δe e G c m ≫ c ⊴ₗ G.map f
  rw [← μe_naturality_right_assoc, μe_comp_δe, μe_comp_δe_assoc, Category.comp_id]

theorem δe_associativity (c d : C) (m : RestrictAlong e.functor M) :
    δe e G (c ⊗ d) m ≫ (αₗ c d (G.obj m)).hom =
      G.map (αₗ c d m).hom ≫ δe e G c (d ⊙ₗ m) ≫ c ⊴ₗ δe e G d m := by
  rw [← cancel_epi (μeIso e G (c ⊗ d) m).hom]
  change μe e G (c ⊗ d) m ≫ δe e G (c ⊗ d) m ≫ (αₗ c d (G.obj m)).hom =
    μe e G (c ⊗ d) m ≫ G.map (αₗ c d m).hom ≫ δe e G c (d ⊙ₗ m) ≫ c ⊴ₗ δe e G d m
  rw [μe_comp_δe_assoc, ← Category.assoc (μe e G (c ⊗ d) m), μe_associativity]
  simp only [Category.assoc]
  rw [μe_comp_δe_assoc, ← actionHomRight_comp, μe_comp_δe, actionHomRight_id, Category.comp_id]

theorem δe_unitality_inv (m : RestrictAlong e.functor M) :
    (λₗ[C] (G.obj m)).inv = G.map (λₗ[C] m).inv ≫ δe e G (𝟙_ C) m := by
  rw [← cancel_epi (λₗ[C] (G.obj m)).hom, Iso.hom_inv_id, μe_unitality e G m, Category.assoc,
    ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp, μe_comp_δe]

/-- A `C'`-module structure on a functor extends along an equivalence `e : C' ≌ C` to a
`C`-module structure. -/
@[instance_reducible]
def extendLeftLinear : G.LeftLinear C where
  μₗ c m := μe e G c m
  δₗ c m := δe e G c m
  μₗ_naturality_left f m := μe_naturality_left e G f m
  μₗ_naturality_right c _ _ f := μe_naturality_right e G c f
  μₗ_associativity c d m := μe_associativity e G c d m
  μₗ_unitality m := μe_unitality e G m
  δₗ_naturality_left f m := δe_naturality_left e G f m
  δₗ_naturality_right c _ _ f := δe_naturality_right e G c f
  δₗ_associativity c d m := δe_associativity e G c d m
  δₗ_unitality_inv m := δe_unitality_inv e G m
  μₗ_comp_δₗ c m := μe_comp_δe e G c m
  δₗ_comp_μₗ c m := δe_comp_μe e G c m

omit [e.inverse.Monoidal] [e.IsMonoidal] in
/-- The inverse of the extended module structure restricts to the given one. -/
theorem δe_functor_obj (x : C') (m : RestrictAlong e.functor M) :
    δe e G (e.functor.obj x) m = δr G x m := by
  unfold δe
  rw [counitAt_inv_functor, counitAt_hom_functor, ← δr_naturality_left, ← G.map_comp_assoc,
    ← comp_actionHomLeft, ← e.functor.map_comp, Iso.hom_inv_id, e.functor.map_id,
    id_actionHomLeft, G.map_id, Category.id_comp]

end Extend

section Linear

variable {k : Type w} [Field k] {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C]
  {F : C' ⥤ C} {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]

instance preadditive : Preadditive (RestrictAlong F M) := inferInstanceAs (Preadditive M)

instance linear : Linear k (RestrictAlong F M) := inferInstanceAs (Linear k M)

end Linear

section ModuleEnd

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- A module endofunctor over `C`, as a module endofunctor over `C'`. -/
def restrictObj (F : C' ⥤ C) [F.Monoidal] (G : ModuleEnd k C (RestrictAlong F M)) :
    ModuleEnd k C' (RestrictAlong F M) where
  toFunctor := G.toFunctor
  additive := G.additive
  linear := G.linear
  preservesFiniteColimits := G.preservesFiniteColimits
  leftLinear := restrictLeftLinear G.toFunctor

variable (k M) in
/-- Restriction of module endofunctors along a monoidal functor `F : C' ⥤ C`: the same
functors and the same natural transformations. -/
def restrictFunctor (F : C' ⥤ C) [F.Monoidal] :
    ModuleEnd k C (RestrictAlong F M) ⥤ ModuleEnd k C' (RestrictAlong F M) where
  obj := restrictObj F
  map ν := ⟨ν.1, fun c m => ν.2 (F.obj c) m⟩

variable (F : C' ⥤ C) [F.Monoidal]

@[simp]
theorem restrictFunctor_obj_toFunctor (G : ModuleEnd k C (RestrictAlong F M)) :
    ((restrictFunctor k M F).obj G).toFunctor = G.toFunctor := rfl

@[simp]
theorem natTrans_restrictFunctor_map {G G' : ModuleEnd k C (RestrictAlong F M)} (ν : G ⟶ G') :
    ModuleEnd.natTrans ((restrictFunctor k M F).map ν) = ModuleEnd.natTrans ν := rfl

instance restrictFunctor_faithful : (restrictFunctor k M F).Faithful where
  map_injective {_ _ a b} h := by
    have h' : ((restrictFunctor k M F).map a).1 = ((restrictFunctor k M F).map b).1 :=
      congrArg Subtype.val h
    exact Subtype.ext h'

omit [Preadditive M] [Linear k M] in
/-- A natural transformation that commutes with the module structures of two functors at an
object `c'` of the acting category commutes with them at every object isomorphic to `c'`. -/
theorem δₗ_comm_of_iso {G G' : M ⥤ M} [G.LeftLinear C] [G'.LeftLinear C] (ν : G ⟶ G')
    {c c' : C} (i : c' ≅ c) (m : M)
    (h : δₗ G c' m ≫ c' ⊴ₗ ν.app m = ν.app (c' ⊙ₗ m) ≫ δₗ G' c' m) :
    δₗ G c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ G' c m := by
  have hG : δₗ G c m = G.map (i.inv ⊵ₗ m) ≫ δₗ G c' m ≫ i.hom ⊵ₗ G.obj m := by
    rw [δₗ_naturality_left_assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
      Category.comp_id]
  have hG' : δₗ G' c m = G'.map (i.inv ⊵ₗ m) ≫ δₗ G' c' m ≫ i.hom ⊵ₗ G'.obj m := by
    rw [δₗ_naturality_left_assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
      Category.comp_id]
  rw [hG, hG', Category.assoc, Category.assoc, ← action_exchange, reassoc_of% h,
    ν.naturality_assoc]

instance restrictFunctor_full [F.EssSurj] : (restrictFunctor k M F).Full where
  map_surjective {G G'} ξ :=
    ⟨⟨ξ.1, fun c m => δₗ_comm_of_iso (G := G.toFunctor) (G' := G'.toFunctor) ξ.1
      (F.objObjPreimageIso c) m (ξ.2 (F.objPreimage c) m)⟩, rfl⟩

variable (e : C' ≌ C) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- A module endofunctor over `C'`, as a module endofunctor over `C`, for an equivalence
`e : C' ≌ C`. -/
def extendObj (H : ModuleEnd k C' (RestrictAlong e.functor M)) :
    ModuleEnd k C (RestrictAlong e.functor M) where
  toFunctor := H.toFunctor
  additive := H.additive
  linear := H.linear
  preservesFiniteColimits := H.preservesFiniteColimits
  leftLinear := extendLeftLinear e H.toFunctor

/-- Extending a module structure along an equivalence and restricting it gives it back. -/
def restrictExtendIso (H : ModuleEnd k C' (RestrictAlong e.functor M)) :
    (restrictFunctor k M e.functor).obj (extendObj e H) ≅ H :=
  ModuleEnd.isoMk (Iso.refl _) (fun c m => by
    change δe e H.toFunctor (e.functor.obj c) m ≫ e.functor.obj c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ δr H.toFunctor c m
    rw [δe_functor_obj, actionHomRight_id, Category.comp_id, Category.id_comp])

instance restrictFunctor_essSurj : (restrictFunctor k M e.functor).EssSurj where
  mem_essImage H := ⟨extendObj e H, ⟨restrictExtendIso e H⟩⟩

end ModuleEnd

section Monoidal

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (F : C' ⥤ C) [F.Monoidal]

variable (k M) in
/-- Restriction of module endofunctors, between the monoidal opposites of the categories of
module endofunctors. -/
def restrictFunctorMop :
    (ModuleEnd k C (RestrictAlong F M))ᴹᵒᵖ ⥤ (ModuleEnd k C' (RestrictAlong F M))ᴹᵒᵖ where
  obj X := MonoidalOpposite.mop ((restrictFunctor k M F).obj X.unmop)
  map f := ((restrictFunctor k M F).map f.unmop).mop

@[simp]
theorem restrictFunctorMop_obj_unmop_toFunctor (X : (ModuleEnd k C (RestrictAlong F M))ᴹᵒᵖ) :
    ((restrictFunctorMop k M F).obj X).unmop.toFunctor = X.unmop.toFunctor := rfl

@[simp]
theorem natTrans_restrictFunctorMop_map_unmop {X Y : (ModuleEnd k C (RestrictAlong F M))ᴹᵒᵖ}
    (f : X ⟶ Y) :
    ModuleEnd.natTrans ((restrictFunctorMop k M F).map f).unmop = ModuleEnd.natTrans f.unmop :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction between the monoidal opposites is monoidal, with identity structure
isomorphisms. -/
instance restrictFunctorMopMonoidal : (restrictFunctorMop k M F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; apply Quiver.Hom.unmop_inj; ext m; simp
      μIso_hom_natural_right := by intros; apply Quiver.Hom.unmop_inj; ext m; simp
      associativity := by intros; apply Quiver.Hom.unmop_inj; ext m; simp
      left_unitality := by intros; apply Quiver.Hom.unmop_inj; ext m; simp
      right_unitality := by intros; apply Quiver.Hom.unmop_inj; ext m; simp }

instance restrictFunctorMop_faithful : (restrictFunctorMop k M F).Faithful where
  map_injective h :=
    Quiver.Hom.unmop_inj ((restrictFunctor k M F).map_injective (congrArg Quiver.Hom.unmop h))

instance restrictFunctorMop_full [F.EssSurj] : (restrictFunctorMop k M F).Full where
  map_surjective f :=
    ⟨((restrictFunctor k M F).preimage f.unmop).mop,
      Quiver.Hom.unmop_inj ((restrictFunctor k M F).map_preimage f.unmop)⟩

instance restrictFunctorMop_essSurj (e : C' ≌ C) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] : (restrictFunctorMop k M e.functor).EssSurj where
  mem_essImage X :=
    ⟨MonoidalOpposite.mop ((restrictFunctor k M e.functor).objPreimage X.unmop),
      ⟨((restrictFunctor k M e.functor).objObjPreimageIso X.unmop).mop⟩⟩

instance restrictFunctorMop_isEquivalence (e : C' ≌ C) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] : (restrictFunctorMop k M e.functor).IsEquivalence where

end Monoidal

/-- The action of `C` on the synonym is bilinear on morphisms, as it is on `M`. -/
theorem actionLinear {k : Type w} [Field k] {C' : Type u₁} [Category.{v₁} C']
    {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    {F : C' ⥤ C} [ActionLinear k C M] : ActionLinear k C (RestrictAlong F M) :=
  inferInstanceAs (ActionLinear k C M)

attribute [local instance] actionLinear

section Exact

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {F : C' ⥤ C} [F.Monoidal]

instance restrictActionLinear [F.Additive] [F.Linear k] [ActionLinear k C M] :
    ActionLinear k C' (RestrictAlong F M) where
  add_actionHomLeft f g m := by
    rw [actionHomLeft_eq, F.map_add, ActionLinear.add_actionHomLeft (k := k)]
    rfl
  actionHomRight_add c _ _ f g := ActionLinear.actionHomRight_add (k := k) (F.obj c) f g
  smul_actionHomLeft r _ _ f m := by
    rw [actionHomLeft_eq, F.map_smul, ActionLinear.smul_actionHomLeft]
    rfl
  actionHomRight_smul r c _ _ f := ActionLinear.actionHomRight_smul r (F.obj c) f

instance isLocallyFinite [IsLocallyFinite k M] : IsLocallyFinite k (RestrictAlong F M) :=
  inferInstanceAs (IsLocallyFinite k M)

/-- A module category over `C` is a module category over `C'` through an exact linear monoidal
functor `C' ⥤ C`. -/
instance isModuleCategory [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [IsModuleCategory k C M] :
    IsModuleCategory k C' (RestrictAlong F M) where
  preservesFiniteLimits_actionRight m := by
    have : PreservesFiniteLimits (actionRight C m) :=
      IsModuleCategory.preservesFiniteLimits_actionRight (k := k) (C := C) (M := M) m
    exact comp_preservesFiniteLimits F (actionRight C m)
  preservesFiniteColimits_actionRight m := by
    have : PreservesFiniteColimits (actionRight C m) :=
      IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := C) (M := M) m
    exact comp_preservesFiniteColimits F (actionRight C m)

/-- An exact module category over `C` is an exact module category over `C'` through an exact
linear monoidal functor `C' ⥤ C` that preserves projective objects. -/
instance isExactModuleCategory [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesProjectiveObjects] [IsExactModuleCategory k C M] :
    IsExactModuleCategory k C' (RestrictAlong F M) where
  projective_actionObj P m hP :=
    IsExactModuleCategory.projective_actionObj (k := k) (C := C) (M := M) (F.obj P) m
      (F.projective_obj_of_projective hP)

end Exact

section Mop

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] (F : C' ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]

instance restrictFunctorMop_additive : (restrictFunctorMop k M F).Additive where
  map_add := by intros; apply Quiver.Hom.unmop_inj; ext m; rfl

instance restrictFunctorMop_linear : (restrictFunctorMop k M F).Linear k where
  map_smul := by intros; apply Quiver.Hom.unmop_inj; ext m; rfl

end Mop

end RestrictAlong

section Equivalent

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

attribute [local instance] RestrictAlong.action RestrictAlong.actionLinear

/-- Along a linear monoidal equivalence `e : C' ≌ C`, the category of module endofunctors of
`M` over `C` and that of `M` over `C'`, both with the reversed tensor product, are tensor
equivalent. -/
theorem isTensorEquivalent_mop_moduleEnd_restrictAlong [ActionLinear k C M] (e : C' ≌ C)
    [e.functor.Monoidal] [e.functor.Additive] [e.functor.Linear k] :
    IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ
      (ModuleEnd k C' (RestrictAlong e.functor M))ᴹᵒᵖ := by
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have h : IsTensorEquivalent k (ModuleEnd k C (RestrictAlong e.functor M))ᴹᵒᵖ
      (ModuleEnd k C' (RestrictAlong e.functor M))ᴹᵒᵖ :=
    ⟨RestrictAlong.restrictFunctorMop k M e.functor, inferInstance,
      IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  exact h

/-- Categorical Morita equivalence does not see tensor equivalence in its first argument, in
the form that does not mention the notion: if `D` is tensor equivalent to the dual category,
with the reversed tensor product, of an exact module category `M` over `C`, and `C'` is tensor
equivalent to `C`, then `D` is so for an exact module category over `C'`, in the universes of
`M`: the category `M` with `C'` acting through the equivalence. -/
theorem exists_isExactModuleCategory_of_isTensorEquivalent
    {D : Type u₄} [Category.{v₄} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsTensorEquivalent k C' C) [IsExactModuleCategory k C M]
    (hD : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    ∃ (M' : Type u₃) (_ : Category.{v₃} M') (_ : Preadditive M') (_ : Linear k M')
      (_ : MonoidalLeftAction C' M') (_ : IsExactModuleCategory k C' M'),
      IsTensorEquivalent k D (ModuleEnd k C' M')ᴹᵒᵖ := by
  obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k C' C).1 h
  exact ⟨RestrictAlong e.functor M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hD.trans (isTensorEquivalent_mop_moduleEnd_restrictAlong e)⟩

end Equivalent

end TensorCat

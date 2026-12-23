/-
Precomposing functors over the Drinfeld centre with the multiplication by an object.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Action
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Precomposition with left multiplications

An object `d` of `D` acts on functors over the centre by `G ↦ G (d ⊗ -)`, the half-braiding of a
central object moving it across `d`. This commutes strictly with the action of `C`, so it is a
module functor with identity structure morphisms.

* `TensorCat.ModFunctor.precompObj d G`: the functor `x ↦ G (d ⊗ x)` over the centre;
* `TensorCat.ModFunctor.precomp d`: the functor `G ↦ G (d ⊗ -)`, an additive linear module
  functor;
* `TensorCat.ModFunctor.precompMap f`, `precompUnit`, `precompTensor`: its dependence on `d`.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DrinfeldCenter Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]

/-- The half-braiding of a central object, moving it across `d` inside a product. -/
def crossIso (Z : DrinfeldCenter D) (d x : D) :
    (forget D).obj Z ⊗ d ⊗ x ≅ d ⊗ (forget D).obj Z ⊗ x :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (halfBraiding Z d) x ≪≫ α_ _ _ _

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The crossing isomorphism is the half-braiding between associators. -/
theorem crossIso_hom (Z : DrinfeldCenter D) (d x : D) :
    (crossIso Z d x).hom =
      (α_ _ _ _).inv ≫ (halfBraiding Z d).hom ▷ x ≫ (α_ _ _ _).hom := rfl

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The crossing is natural in the central object. -/
@[reassoc]
theorem crossIso_naturality_left {Z Z' : DrinfeldCenter D} (f : Z ⟶ Z') (d x : D) :
    (forget D).map f ▷ (d ⊗ x) ≫ (crossIso Z' d x).hom =
      (crossIso Z d x).hom ≫ d ◁ ((forget D).map f ▷ x) := by
  simp only [crossIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, halfBraiding_comm,
    comp_whiskerRight_assoc, associator_naturality_middle]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The crossing is natural in the last factor. -/
@[reassoc]
theorem crossIso_naturality_right (Z : DrinfeldCenter D) (d : D) {x x' : D} (f : x ⟶ x') :
    (forget D).obj Z ◁ (d ◁ f) ≫ (crossIso Z d x').hom =
      (crossIso Z d x).hom ≫ d ◁ ((forget D).obj Z ◁ f) := by
  simp only [crossIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The crossing is natural in the crossed object. -/
@[reassoc]
theorem crossIso_naturality_middle (Z : DrinfeldCenter D) {d d' : D} (f : d ⟶ d') (x : D) :
    (forget D).obj Z ◁ (f ▷ x) ≫ (crossIso Z d' x).hom =
      (crossIso Z d x).hom ≫ f ▷ ((forget D).obj Z ⊗ x) := by
  simp only [crossIso_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    halfBraiding_naturality, comp_whiskerRight_assoc, associator_naturality_left]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- Moving a product of central objects across `d` is moving one after the other. -/
theorem crossIso_tensor (Z Z' : DrinfeldCenter D) (d x : D) :
    (forgetAssoc Z Z' (d ⊗ x)).hom ≫ (forget D).obj Z ◁ (crossIso Z' d x).hom ≫
        (crossIso Z d ((forget D).obj Z' ⊗ x)).hom =
      (crossIso (Z ⊗ Z') d x).hom ≫ d ◁ (forgetAssoc Z Z' x).hom := by
  change (α_ ((forget D).obj Z) ((forget D).obj Z') (d ⊗ x)).hom ≫
      (forget D).obj Z ◁ ((α_ _ _ _).inv ≫ (halfBraiding Z' d).hom ▷ x ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ (halfBraiding Z d).hom ▷ ((forget D).obj Z' ⊗ x) ≫ (α_ _ _ _).hom) =
    ((α_ ((forget D).obj Z ⊗ (forget D).obj Z') d x).inv ≫
      ((α_ _ _ _).hom ≫ (forget D).obj Z ◁ (halfBraiding Z' d).hom ≫ (α_ _ _ _).inv ≫
        (halfBraiding Z d).hom ▷ (forget D).obj Z' ≫ (α_ _ _ _).hom) ▷ x ≫ (α_ _ _ _).hom) ≫
      d ◁ (α_ ((forget D).obj Z) ((forget D).obj Z') x).hom
  monoidal

omit [Preadditive D] [MonoidalPreadditive D] in
/-- Moving the unit of the centre across `d` is trivial. -/
theorem crossIso_unit (d x : D) :
    (crossIso (𝟙_ (DrinfeldCenter D)) d x).hom ≫ d ◁ (forgetUnitor x).hom =
      (forgetUnitor (d ⊗ x)).hom := by
  change ((α_ (𝟙_ D) d x).inv ≫ ((λ_ d).hom ≫ (ρ_ d).inv) ▷ x ≫ (α_ _ _ _).hom) ≫
      d ◁ (λ_ x).hom = (λ_ (d ⊗ x)).hom
  monoidal

/-- The functor `x ↦ G (d ⊗ x)` over the centre. -/
def precompObj (d : D) (G : ModFunctor k P) : ModFunctor k P where
  toFunctor := tensorLeft d ⋙ G.toFunctor
  additive := inferInstance
  linear := inferInstance
  iso Z x := G.iso Z (d ⊗ x) ≪≫ G.toFunctor.mapIso (crossIso Z d x)
  iso_naturality_left {Z Z'} f x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [reassoc_of% G.iso_naturality_left f (d ⊗ x), ← G.toFunctor.map_comp,
      crossIso_naturality_left, Category.assoc]
  iso_naturality_right Z {x x'} f := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [reassoc_of% G.iso_naturality_right Z (d ◁ f), ← G.toFunctor.map_comp,
      crossIso_naturality_right, Category.assoc]
  iso_assoc Z Z' x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% G.iso_naturality_right Z (crossIso Z' d x).hom,
      ← reassoc_of% G.iso_assoc Z Z' (d ⊗ x), ← G.toFunctor.map_comp, ← G.toFunctor.map_comp,
      ← G.toFunctor.map_comp, crossIso_tensor]
  iso_unit x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [Category.assoc]
    rw [← G.toFunctor.map_comp, crossIso_unit, G.iso_unit]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The underlying functor of a precomposition is the composite with tensoring on the left. -/
@[simp]
theorem precompObj_toFunctor (d : D) (G : ModFunctor k P) :
    (precompObj d G).toFunctor = tensorLeft d ⋙ G.toFunctor := rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The structure morphism of a precomposition is the old one followed by the crossing. -/
theorem precompObj_iso_hom (d : D) (G : ModFunctor k P) (Z : DrinfeldCenter D) (x : D) :
    ((precompObj d G).iso Z x).hom =
      (G.iso Z (d ⊗ x)).hom ≫ G.toFunctor.map (crossIso Z d x).hom := rfl

/-- Precomposition with `d ⊗ -` as a functor. -/
def precomp (d : D) : ModFunctor k P ⥤ ModFunctor k P where
  obj := precompObj d
  map {G G'} f := homMk (fun x => app f (d ⊗ x)) (fun g => app_naturality f (d ◁ g))
    (fun Z x => by
      simp only [precompObj_iso_hom, precompObj_toFunctor, Functor.comp_obj]
      rw [← Category.assoc]
      erw [app_comm f Z (d ⊗ x)]
      rw [Category.assoc, Category.assoc, app_naturality])
  map_id G := hom_ext fun x => rfl
  map_comp f g := hom_ext fun x => rfl

/-- Precomposition sends an object to the precomposed functor. -/
@[simp]
theorem precomp_obj (d : D) (G : ModFunctor k P) :
    (precomp d).obj G = precompObj d G := rfl

instance (d : D) : (precomp d : ModFunctor k P ⥤ ModFunctor k P).Additive where
  map_add := hom_ext fun _ => rfl

instance (d : D) : (precomp d : ModFunctor k P ⥤ ModFunctor k P).Linear k where
  map_smul _ _ := hom_ext fun _ => rfl

/-- Precomposition commutes with the action of `C`. -/
def precompActionIso (d : D) (c : C) (G : ModFunctor k P) :
    c ⊙ₗ (precomp d).obj G ≅ (precomp d).obj (c ⊙ₗ G) :=
  isoMk (fun x => Iso.refl (c ⊗ G.toFunctor.obj (d ⊗ x)))
    (fun g => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun Z x => by
      change (value P).obj Z ◁ 𝟙 (c ⊗ G.toFunctor.obj (d ⊗ x)) ≫
          ((α_ _ _ _).inv ≫ (swap P Z c).hom ▷ G.toFunctor.obj (d ⊗ x) ≫ (α_ _ _ _).hom ≫
            c ◁ (G.iso Z (d ⊗ x)).hom) ≫ c ◁ G.toFunctor.map (crossIso Z d x).hom =
        ((α_ _ _ _).inv ≫ (swap P Z c).hom ▷ G.toFunctor.obj (d ⊗ x) ≫ (α_ _ _ _).hom ≫
          c ◁ ((G.iso Z (d ⊗ x)).hom ≫ G.toFunctor.map (crossIso Z d x).hom)) ≫
            𝟙 (c ⊗ G.toFunctor.obj (d ⊗ ((forget D).obj Z ⊗ x)))
      simp [-forget_obj_tensor])

/-- Precomposition is a module functor. -/
instance precompLeftLinear (d : D) :
    (precomp d : ModFunctor k P ⥤ ModFunctor k P).LeftLinear C where
  μₗ c G := (precompActionIso d c G).hom
  δₗ c G := (precompActionIso d c G).inv
  μₗ_naturality_left f G := hom_ext fun x =>
    (Category.comp_id (f ▷ G.toFunctor.obj (d ⊗ x))).trans (Category.id_comp _).symm
  μₗ_naturality_right c _ _ f := hom_ext fun x =>
    (Category.comp_id (c ◁ app f (d ⊗ x))).trans (Category.id_comp _).symm
  μₗ_associativity c c' G := hom_ext fun x => by
    change 𝟙 _ ≫ (α_ c c' (G.toFunctor.obj (d ⊗ x))).hom =
      (α_ c c' (G.toFunctor.obj (d ⊗ x))).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
    simp
  μₗ_unitality G := hom_ext fun x => (Category.id_comp _).symm
  δₗ_naturality_left f G := hom_ext fun x =>
    (Category.comp_id (f ▷ G.toFunctor.obj (d ⊗ x))).trans (Category.id_comp _).symm
  δₗ_naturality_right c _ _ f := hom_ext fun x =>
    (Category.comp_id (c ◁ app f (d ⊗ x))).trans (Category.id_comp _).symm
  δₗ_associativity c c' G := hom_ext fun x => by
    change 𝟙 _ ≫ (α_ c c' (G.toFunctor.obj (d ⊗ x))).hom =
      (α_ c c' (G.toFunctor.obj (d ⊗ x))).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
    simp
  δₗ_unitality_inv G := hom_ext fun x => (Category.comp_id _).symm
  μₗ_comp_δₗ c G := (precompActionIso d c G).hom_inv_id
  δₗ_comp_μₗ c G := (precompActionIso d c G).inv_hom_id

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- A morphism of `D` gives a natural transformation of precompositions. -/
def precompMap {d d' : D} (f : d ⟶ d') :
    (precomp d : ModFunctor k P ⥤ ModFunctor k P) ⟶ precomp d' where
  app G := homMk (fun x => G.toFunctor.map (f ▷ x))
    (fun g => by
      simp only [precomp_obj, precompObj_toFunctor, Functor.comp_map, ← G.toFunctor.map_comp]
      exact congrArg G.toFunctor.map (whisker_exchange f g))
    (fun Z x => by
      change (value P).obj Z ◁ G.toFunctor.map (f ▷ x) ≫
          (G.iso Z (d' ⊗ x)).hom ≫ G.toFunctor.map (crossIso Z d' x).hom =
        ((G.iso Z (d ⊗ x)).hom ≫ G.toFunctor.map (crossIso Z d x).hom) ≫
          G.toFunctor.map (f ▷ ((forget D).obj Z ⊗ x))
      rw [reassoc_of% G.iso_naturality_right Z (f ▷ x), Category.assoc, ← G.toFunctor.map_comp,
        ← G.toFunctor.map_comp, crossIso_naturality_middle])
  naturality G G' g := hom_ext fun x => (app_naturality g (f ▷ x)).symm

/-- Precomposition with the unit object is the identity. -/
def precompUnit (G : ModFunctor k P) : (precomp (𝟙_ D)).obj G ≅ G :=
  isoMk (fun x => G.toFunctor.mapIso (λ_ x))
    (fun g => by
      simp only [precomp_obj, precompObj_toFunctor, Functor.comp_map, Functor.mapIso_hom,
        ← G.toFunctor.map_comp]
      exact congrArg G.toFunctor.map (leftUnitor_naturality g))
    (fun Z x => by
      change (value P).obj Z ◁ G.toFunctor.map (λ_ x).hom ≫ (G.iso Z x).hom =
        ((G.iso Z (𝟙_ D ⊗ x)).hom ≫ G.toFunctor.map (crossIso Z (𝟙_ D) x).hom) ≫
          G.toFunctor.map (λ_ ((forget D).obj Z ⊗ x)).hom
      rw [G.iso_naturality_right Z (λ_ x).hom, Category.assoc, ← G.toFunctor.map_comp]
      congr 2
      simp only [crossIso_hom]
      rw [show (halfBraiding Z (𝟙_ D)).hom = (ρ_ _).hom ≫ (λ_ _).inv from
        (congrArg (forget D).map (braiding_tensorUnit_right Z)).trans (by
          rw [Functor.map_comp, forget_map_rightUnitor_hom, forget_map_leftUnitor_inv]
          rfl)]
      monoidal)

/-- Precomposition with a tensor product is the composite of the precompositions. -/
def precompTensor (d d' : D) (G : ModFunctor k P) :
    (precomp d').obj ((precomp d).obj G) ≅ (precomp (d ⊗ d')).obj G :=
  isoMk (fun x => G.toFunctor.mapIso (α_ d d' x).symm)
    (fun g => by
      simp only [precomp_obj, precompObj_toFunctor, Functor.comp_map, Functor.mapIso_hom,
        ← G.toFunctor.map_comp]
      exact congrArg G.toFunctor.map (associator_inv_naturality_right d d' g))
    (fun Z x => by
      simp only [precomp_obj, precompObj_iso_hom, Functor.mapIso_hom, precompObj_toFunctor,
        Functor.comp_map, Category.assoc]
      rw [reassoc_of% G.iso_naturality_right Z (α_ d d' x).symm.hom, ← G.toFunctor.map_comp,
        ← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
      congr 2
      change _ ≫ (crossIso Z (d ⊗ d') x).hom =
        (crossIso Z d (d' ⊗ x)).hom ≫ d ◁ (crossIso Z d' x).hom ≫ (α_ d d' _).inv
      simp only [crossIso_hom, halfBraiding_tensor, Iso.symm_hom]
      monoidal)

end ModFunctor

end TensorCat

import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Module endomorphisms of a module functor out of the regular module

Let a monoidal category `C` act on a category `N`, and let `T : C ⥤ N` be a functor with a module
structure `δ c y : T (c ⊗ y) ≅ c ⊙ T y` for the action of `C` on itself: natural, associative
and unital. Then `T` is isomorphic, as a module functor, to `c ↦ c ⊙ T 𝟙`, through
`T c ≅ T (c ⊗ 𝟙) ≅ c ⊙ T 𝟙`; hence a module endomorphism of `T` is freely given by its value at
the unit object (`TensorCat.exists_natTrans_app_unit_eq`).

The module structure is given by its components and their laws, not as an instance of
`Functor.OplaxLeftLinear`, so that the statement applies to a functor whose source is `C` only
up to unfolding.
-/

universe v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {N : Type u'} [Category.{v'} N]
  [MonoidalLeftAction C N]

/-- A module endomorphism of a module functor out of `C`, acting on itself, is freely given by
its value at the unit object: if `δ c y : T (c ⊗ y) ⟶ c ⊙ T y` is invertible, natural in `c` and
in `y`, associative and unital, then every endomorphism `g` of `T 𝟙` is the value at `𝟙` of a
natural transformation `η : T ⟶ T` that commutes with `δ`. With
`θ c = T (ρ_ c)⁻¹ ≫ δ c 𝟙 : T c ≅ c ⊙ T 𝟙`, it is `η c = θ c ≫ c ⊴ g ≫ (θ c)⁻¹`. -/
theorem exists_natTrans_app_unit_eq (T : C ⥤ N) (δ : ∀ c y : C, T.obj (c ⊗ y) ⟶ c ⊙ₗ T.obj y)
    [∀ c y, IsIso (δ c y)]
    (hl : ∀ {c c' : C} (f : c ⟶ c') (y : C), T.map (f ▷ y) ≫ δ c' y = δ c y ≫ f ⊵ₗ T.obj y)
    (hr : ∀ (c : C) {y y' : C} (g : y ⟶ y'), T.map (c ◁ g) ≫ δ c y' = δ c y ≫ c ⊴ₗ T.map g)
    (ha : ∀ c c' y : C, δ (c ⊗ c') y ≫ (αₗ c c' (T.obj y)).hom =
      T.map (α_ c c' y).hom ≫ δ c (c' ⊗ y) ≫ c ⊴ₗ δ c' y)
    (hu : ∀ y : C, δ (𝟙_ C) y ≫ (λₗ (T.obj y)).hom = T.map (λ_ y).hom)
    (g : T.obj (𝟙_ C) ⟶ T.obj (𝟙_ C)) :
    ∃ η : T ⟶ T, (∀ c y : C, δ c y ≫ c ⊴ₗ η.app y = η.app (c ⊗ y) ≫ δ c y) ∧
      η.app (𝟙_ C) = g := by
  -- the comparison `θ c : T c ≅ c ⊙ T 𝟙`
  let θ : ∀ c : C, T.obj c ≅ c ⊙ₗ T.obj (𝟙_ C) := fun c =>
    T.mapIso (ρ_ c).symm ≪≫ asIso (δ c (𝟙_ C))
  have θ_hom : ∀ c, (θ c).hom = T.map (ρ_ c).inv ≫ δ c (𝟙_ C) := fun c => rfl
  -- `θ` is natural
  have θ_nat : ∀ {c c' : C} (f : c ⟶ c'),
      T.map f ≫ (θ c').hom = (θ c).hom ≫ f ⊵ₗ T.obj (𝟙_ C) := by
    intro c c' f
    rw [θ_hom, θ_hom, ← T.map_comp_assoc, rightUnitor_inv_naturality, T.map_comp_assoc, hl,
      Category.assoc]
  -- `θ` is a morphism of module functors
  have θ_mod : ∀ c y : C, δ c y ≫ c ⊴ₗ (θ y).hom =
      (θ (c ⊗ y)).hom ≫ (αₗ c y (T.obj (𝟙_ C))).hom := by
    intro c y
    rw [θ_hom, θ_hom, Category.assoc, ha, ← T.map_comp_assoc, ← whiskerLeft_rightUnitor_inv,
      reassoc_of% (hr c (ρ_ y).inv), actionHomRight_comp]
  have θ_mod' : ∀ c y : C, (αₗ c y (T.obj (𝟙_ C))).hom ≫ c ⊴ₗ (θ y).inv =
      (θ (c ⊗ y)).inv ≫ δ c y := by
    intro c y
    rw [← cancel_epi (θ (c ⊗ y)).hom, ← reassoc_of% (θ_mod c y), ← actionHomRight_comp,
      Iso.hom_inv_id, actionHomRight_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have θ_nat' : ∀ {c c' : C} (f : c ⟶ c'),
      f ⊵ₗ T.obj (𝟙_ C) ≫ (θ c').inv = (θ c).inv ≫ T.map f := by
    intro c c' f
    rw [← cancel_epi (θ c).hom, ← reassoc_of% (θ_nat f), Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  -- `θ` at the unit object is the unit isomorphism of the action
  have θ_unit : (θ (𝟙_ C)).hom = (λₗ (T.obj (𝟙_ C))).inv := by
    rw [θ_hom, ← cancel_mono (λₗ (T.obj (𝟙_ C))).hom, Category.assoc, hu, ← T.map_comp,
      Iso.inv_hom_id, unitors_equal, Iso.inv_hom_id, T.map_id]
  refine ⟨{ app := fun c => (θ c).hom ≫ c ⊴ₗ g ≫ (θ c).inv, naturality := ?_ }, ?_, ?_⟩
  · intro c c' f
    rw [reassoc_of% (θ_nat f), ← action_exchange_assoc, θ_nat', Category.assoc, Category.assoc]
  · intro c y
    dsimp only
    rw [actionHomRight_comp, actionHomRight_comp, reassoc_of% (θ_mod c y), tensor_actionHomRight,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← θ_mod',
      Iso.inv_hom_id_assoc]
  · have θ_unit' : (θ (𝟙_ C)).inv = (λₗ (T.obj (𝟙_ C))).hom := by
      rw [← cancel_epi (θ (𝟙_ C)).hom, Iso.hom_inv_id, θ_unit, Iso.inv_hom_id]
    dsimp only
    rw [θ_unit, θ_unit', Iso.inv_comp_eq]
    exact (actionUnitIso_hom_naturality g).symm

end TensorCat

import Canon.Lemmas.TensorCat.FusionTower.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Retract

/-!
# Injectivity of amplification and the objects of the tower

When the unit object is a retract of `A`, the amplification maps of the tower of `A` are
injective, so the morphisms of every level embed in the limit category, and the functor from `C`
to the limit category is faithful. The tensor product of two objects of the tower is the one
whose level is the sum.

## Main results

* `TensorCat.towerAmp_injective`, `TensorCat.towerAmpLE_injective`,
  `TensorCat.TowerLimit.homMk_injective`, `TensorCat.TowerLimit.ofHom_injective`: injectivity of
  the amplifications and of the maps to the limit.
* `TensorCat.TowerLimit.incl_additive`, `TensorCat.TowerLimit.incl_linear`,
  `TensorCat.TowerLimit.incl_faithful`: the functor from `C` to the limit category.
* `TensorCat.towerObjTensorIso`: `W_m ⊗ W_n ≅ W_{n+m}`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- A morphism `f` is recovered from `A ◁ f` when the unit object is a retract of `A`. -/
theorem eq_retract_whiskerLeft (r : Retract (𝟙_ C) A) {X Y : C} (f : X ⟶ Y) :
    f = (λ_ X).inv ≫ r.i ▷ X ≫ A ◁ f ≫ r.r ▷ Y ≫ (λ_ Y).hom := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, r.retract, id_whiskerRight,
    Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Tensoring with `A` on the left is injective on morphisms when the unit object is a retract
of `A`. -/
theorem whiskerLeft_injective_of_retract (r : Retract (𝟙_ C) A) (X Y : C) :
    Function.Injective fun f : X ⟶ Y => A ◁ f := by
  intro f g h
  have h' : A ◁ f = A ◁ g := h
  rw [eq_retract_whiskerLeft r f, eq_retract_whiskerLeft r g, h']

/-- `W_m ⊗ W_n ≅ W_{n+m}`: for `m = 0` the left unitor, and
`(A ⊗ W_m) ⊗ W_n ≅ A ⊗ (W_m ⊗ W_n) ≅ A ⊗ W_{n+m}` in the step. -/
noncomputable def towerObjTensorIso (A : C) : ∀ m n : ℕ,
    towerObj A m ⊗ towerObj A n ≅ towerObj A (n + m)
  | 0, n => λ_ (towerObj A n)
  | m + 1, n => α_ A (towerObj A m) (towerObj A n) ≪≫ whiskerLeftIso A (towerObjTensorIso A m n)

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C}

/-- Amplification is injective when the unit object is a retract of `A`. -/
theorem towerAmp_injective (r : Retract (𝟙_ C) A) (n : ℕ) (c d : C) :
    Function.Injective (towerAmp A n c d) := by
  intro f g h
  rw [towerAmp_apply, towerAmp_apply] at h
  have h1 : A ◁ f = A ◁ g := by
    have h2 := (cancel_epi (α_ A (towerObj A n) c).hom).mp h
    exact (cancel_mono (α_ A (towerObj A n) d).inv).mp h2
  exact whiskerLeft_injective_of_retract r _ _ h1

/-- Iterated amplification is injective when the unit object is a retract of `A`. -/
theorem towerAmpLE_injective (r : Retract (𝟙_ C) A) {m n : ℕ} (h : m ≤ n) (c d : C) :
    Function.Injective (towerAmpLE A c d h) := by
  induction h with
  | refl =>
    intro f g hfg
    rwa [towerAmpLE_refl, towerAmpLE_refl] at hfg
  | step h ih =>
    intro f g hfg
    rw [towerAmpLE_succ A c d h, towerAmpLE_succ A c d h] at hfg
    exact ih (towerAmp_injective r _ c d hfg)

namespace TowerLimit

/-- The morphisms of each level embed in the limit category when the unit object is a retract
of `A`. -/
theorem homMk_injective (r : Retract (𝟙_ C) A) {c d : TowerLimit A} (n : ℕ) :
    Function.Injective (homMk (c := c) (d := d) n) := by
  intro f g h
  obtain ⟨k, hm, hn, hk⟩ := (homMk_eq_homMk_iff f g).mp h
  exact towerAmpLE_injective r hm c.obj d.obj hk

/-- The functor from `C` to the limit category is additive. -/
instance incl_additive : (incl A).Additive where
  map_add {_ _} {f g} := ofHom_add f g

/-- The functor from `C` to the limit category is linear. -/
instance incl_linear : (incl A).Linear ℂ where
  map_smul f a := ofHom_smul a f

/-- The image in the limit category of a morphism of `C` determines it when the unit object is a
retract of `A`. -/
theorem ofHom_injective (r : Retract (𝟙_ C) A) (c d : C) :
    Function.Injective (ofHom A (c := c) (d := d)) := by
  intro f g h
  have h1 : 𝟙_ C ◁ f = 𝟙_ C ◁ g := homMk_injective r 0 h
  rw [id_whiskerLeft, id_whiskerLeft] at h1
  have h2 := (cancel_epi (λ_ c).hom).mp h1
  exact (cancel_mono (λ_ d).inv).mp h2

/-- The functor from `C` to the limit category is faithful when the unit object is a retract of
`A`. -/
theorem incl_faithful (r : Retract (𝟙_ C) A) : (incl A).Faithful :=
  ⟨fun {c d} _ _ h => ofHom_injective r c d h⟩

end TowerLimit

end TensorCat

import Canon.TensorCat.UnitaryModule
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The snake parameter is an invariant of unitary monoidal functors

In a monoidal category with a dagger, an isometry `s : 𝟙 ⟶ X ⊗ X` solves the conjugate equation
with parameter `β` when the snake `(s† ⊗ X) α⁻¹ (X ⊗ s)` is `β` times the identity of `X`. We
show that unitary monoidal linear functors and unitary isomorphisms of the object preserve `β`,
and that `β` does not change when `s` is replaced by another isometry proportional to it. If
`𝟙 ⟶ Y ⊗ Y` is spanned by one isometry, a unitary monoidal functor that sends `X` to an object
unitarily isomorphic to `Y` therefore matches the parameters of `X` and of `Y`.
-/

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ u₁ v₂ u₂

namespace FreeOrth

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- The snake composite of a morphism `s : 𝟙 ⟶ X ⊗ X`. -/
def snake (X : C) (s : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ s ≫ (α_ X X X).inv ≫ dagger s ▷ X ≫ (λ_ X).hom

/-- An isometry `𝟙 ⟶ X ⊗ X` whose snake is `β`. -/
structure HasSnake (X : C) (s : 𝟙_ C ⟶ X ⊗ X) (β : ℂ) : Prop where
  isometry : s ≫ dagger s = 𝟙 (𝟙_ C)
  snake_eq : snake X s = β • 𝟙 X

section Scalar

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The snake scales by the squared modulus of a scalar. -/
theorem snake_smul (X : C) (s : 𝟙_ C ⟶ X ⊗ X) (z : ℂ) :
    snake X (z • s) = (z * starRingEnd ℂ z) • snake X s := by
  simp only [snake, map_smulₛₗ, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

/-- Proportional isometries have the same parameter, when the identities are nonzero. -/
theorem HasSnake.eq_of_smul {X : C} (hX : 𝟙 X ≠ 0) (hone : (𝟙 (𝟙_ C)) ≠ 0)
    {s s' : 𝟙_ C ⟶ X ⊗ X} {β β' : ℂ} (h : HasSnake X s β) (h' : HasSnake X s' β') (z : ℂ)
    (hz : s' = z • s) : β = β' := by
  subst hz
  have hz1 : z * starRingEnd ℂ z = 1 := by
    have h₁ := h'.isometry
    rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, h.isometry, smul_smul] at h₁
    have h₂ : (z * starRingEnd ℂ z - 1) • 𝟙 (𝟙_ C) = 0 := by
      rw [sub_smul, h₁, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_right hone)
  have h₂ := h'.snake_eq
  rw [snake_smul, hz1, one_smul, h.snake_eq] at h₂
  have h₃ : (β - β') • 𝟙 X = 0 := by rw [sub_smul, h₂, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_right hX)

end Scalar

section Iso

variable (hdag : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
  dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)

include hdag in
/-- A unitary isomorphism carries an isometry with parameter `β` to one with the same
parameter. -/
theorem HasSnake.of_unitary_iso {X Y : C} {s : 𝟙_ C ⟶ X ⊗ X} {β : ℂ} (h : HasSnake X s β)
    (e : X ≅ Y) (he : dagger e.hom = e.inv) : HasSnake Y (s ≫ (e.hom ⊗ₘ e.hom)) β := by
  have hd : dagger (s ≫ (e.hom ⊗ₘ e.hom)) = (e.inv ⊗ₘ e.inv) ≫ dagger s := by
    rw [dagger_comp, hdag, he]
  constructor
  · rw [hd, Category.assoc, ← Category.assoc (e.hom ⊗ₘ e.hom), tensorHom_comp_tensorHom,
      e.hom_inv_id, id_tensorHom_id, Category.id_comp, h.isometry]
  · have hbody : (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ (α_ Y Y Y).inv ≫
        ((e.inv ⊗ₘ e.inv) ≫ dagger s) ▷ Y ≫ (λ_ Y).hom =
          (α_ X X X).inv ≫ dagger s ▷ X ≫ (λ_ X).hom ≫ e.hom := by
      rw [← Category.assoc (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)), associator_inv_naturality, Category.assoc,
        ← tensorHom_id, ← Category.assoc (_ ⊗ₘ e.hom), tensorHom_comp_tensorHom, Category.comp_id,
        ← Category.assoc (e.hom ⊗ₘ e.hom), tensorHom_comp_tensorHom, e.hom_inv_id,
        id_tensorHom_id, Category.id_comp, tensorHom_def, Category.assoc, leftUnitor_naturality]
    have key : e.hom ≫ snake Y (s ≫ (e.hom ⊗ₘ e.hom)) = snake X s ≫ e.hom := by
      simp only [snake, hd, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← hbody]
      simp [tensorHom_def' e.hom]
    rw [h.snake_eq, Linear.smul_comp, Category.id_comp] at key
    rw [← cancel_epi e.hom, key, Linear.comp_smul, Category.comp_id]

end Iso

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]

/-- The image of `s : 𝟙 ⟶ X ⊗ X` under a monoidal functor. -/
def transportedUnit (F : C ⥤ D) [F.Monoidal] {X : C} (s : 𝟙_ C ⟶ X ⊗ X) :
    𝟙_ D ⟶ F.obj X ⊗ F.obj X :=
  ε F ≫ F.map s ≫ δ F X X

/-- The dagger of the image of a unit vector. -/
theorem dagger_transportedUnit {F : C ⥤ D} [F.Monoidal] (hF : IsUnitaryMonoidalFunctor F) {X : C}
    (s : 𝟙_ C ⟶ X ⊗ X) :
    dagger (transportedUnit F s) = μ F X X ≫ F.map (dagger s) ≫ η F := by
  obtain ⟨hmap, hμ, hε⟩ := hF
  rw [transportedUnit, dagger_comp, dagger_comp, ← hμ, dagger_dagger, hε, hmap, Category.assoc]

/-- The image vector has the image of the squared norm as squared norm. -/
theorem transportedUnit_comp_dagger {F : C ⥤ D} [F.Monoidal] (hF : IsUnitaryMonoidalFunctor F)
    {X : C} (s : 𝟙_ C ⟶ X ⊗ X) :
    transportedUnit F s ≫ dagger (transportedUnit F s) = ε F ≫ F.map (s ≫ dagger s) ≫ η F := by
  rw [dagger_transportedUnit hF, transportedUnit]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, F.map_comp]

/-- The snake of the image vector is the image of the snake. -/
theorem snake_transportedUnit {F : C ⥤ D} [F.Monoidal] (hF : IsUnitaryMonoidalFunctor F) {X : C}
    (s : 𝟙_ C ⟶ X ⊗ X) : snake (F.obj X) (transportedUnit F s) = F.map (snake X s) := by
  rw [snake, dagger_transportedUnit hF]
  simp only [snake, transportedUnit, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_leftUnitor]
  simp

/-- A unitary monoidal linear functor preserves the parameter. -/
theorem HasSnake.map {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (hF : IsUnitaryMonoidalFunctor F) {X : C} {s : 𝟙_ C ⟶ X ⊗ X} {β : ℂ} (h : HasSnake X s β) :
    HasSnake (F.obj X) (transportedUnit F s) β := by
  constructor
  · rw [transportedUnit_comp_dagger hF, h.isometry, F.map_id, Category.id_comp,
      Functor.Monoidal.ε_η]
  · rw [snake_transportedUnit hF, h.snake_eq, F.map_smul, F.map_id]

/-- A faithful unitary monoidal linear functor reflects the parameter. -/
theorem HasSnake.of_map {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.Faithful]
    (hF : IsUnitaryMonoidalFunctor F) {X : C} {s : 𝟙_ C ⟶ X ⊗ X} {β : ℂ}
    (h : HasSnake (F.obj X) (transportedUnit F s) β) : HasSnake X s β := by
  refine ⟨F.map_injective ?_, F.map_injective ?_⟩
  · have h₁ := h.isometry
    rw [transportedUnit_comp_dagger hF] at h₁
    rw [F.map_id, ← cancel_epi (ε F), ← cancel_mono (η F), Category.assoc, h₁, Category.comp_id,
      Functor.Monoidal.ε_η]
  · rw [← snake_transportedUnit hF, h.snake_eq, F.map_smul, F.map_id]

omit [DaggerCategory C] [DaggerCategory D] in
/-- A fully faithful linear monoidal functor preserves the dimension of `End (X ⊗ X)`. -/
theorem finrank_end_tensor_eq (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.Full]
    [F.Faithful] {X : C} {Y : D} (e : F.obj X ≅ Y) :
    Module.finrank ℂ (X ⊗ X ⟶ X ⊗ X) = Module.finrank ℂ (Y ⊗ Y ⟶ Y ⊗ Y) := by
  let e' : F.obj (X ⊗ X) ≅ Y ⊗ Y := (Functor.Monoidal.μIso F X X).symm ≪≫ (e ⊗ᵢ e)
  rw [← (Linear.homCongr ℂ e' e').finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap ℂ)
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq

variable [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-- **The parameters agree.** Let a unitary monoidal functor send `X` to an object unitarily
isomorphic to `Y`, and let `𝟙 ⟶ Y ⊗ Y` be spanned by an isometry with parameter `β'`. Then every
parameter `β` of `X` equals `β'`. -/
theorem HasSnake.eq_of_functor {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (hF : IsUnitaryMonoidalFunctor F)
    (hdag : ∀ {W X Y Z : D} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    {X : C} {Y : D} (hY : 𝟙 Y ≠ 0) (hone : (𝟙 (𝟙_ D)) ≠ 0) (e : F.obj X ≅ Y)
    (he : dagger e.hom = e.inv) {s : 𝟙_ C ⟶ X ⊗ X} {t : 𝟙_ D ⟶ Y ⊗ Y} {β β' : ℂ}
    (hs : HasSnake X s β) (ht : HasSnake Y t β')
    (hspan : ∀ r : 𝟙_ D ⟶ Y ⊗ Y, ∃ z : ℂ, r = z • t) : β = β' := by
  obtain ⟨z, hz⟩ := hspan (transportedUnit F s ≫ (e.hom ⊗ₘ e.hom))
  exact (ht.eq_of_smul hY hone ((hs.map hF).of_unitary_iso hdag e he) z hz).symm

end FreeOrth

import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Linear functors from lineator isomorphisms

A functor with natural coherent isomorphisms comparing two left actions, or two right ones, is
linear over them; the conditions on the inverses follow.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

/-- A functor with natural coherent lineator isomorphisms is linear over the action. -/
@[instance_reducible]
def leftLinearOfIso {C D D' : Type*} [Category C] [MonoidalCategory C] [Category D] [Category D']
    [MonoidalLeftAction C D] [MonoidalLeftAction C D'] {F : D ⥤ D'}
    (e : ∀ (c : C) (d : D), c ⊙ₗ F.obj d ≅ F.obj (c ⊙ₗ d))
    (hl : ∀ {c c' : C} (f : c ⟶ c') (d : D),
      f ⊵ₗ F.obj d ≫ (e c' d).hom = (e c d).hom ≫ F.map (f ⊵ₗ d))
    (hr : ∀ (c : C) {d d' : D} (f : d ⟶ d'),
      c ⊴ₗ F.map f ≫ (e c d').hom = (e c d).hom ≫ F.map (c ⊴ₗ f))
    (ha : ∀ (c c' : C) (d : D), (e (c ⊗ c') d).hom ≫ F.map (αₗ c c' d).hom =
      (αₗ c c' (F.obj d)).hom ≫ c ⊴ₗ (e c' d).hom ≫ (e c (c' ⊙ₗ d)).hom)
    (hu : ∀ d : D, (λₗ (F.obj d)).hom = (e (𝟙_ C) d).hom ≫ F.map (λₗ d).hom) :
    F.LeftLinear C where
  μₗ c d := (e c d).hom
  δₗ c d := (e c d).inv
  μₗ_naturality_left := hl
  μₗ_naturality_right := hr
  μₗ_associativity := ha
  μₗ_unitality := hu
  δₗ_naturality_left f d := by
    rw [← cancel_epi (e _ d).hom, ← Category.assoc, ← hl]
    simp
  δₗ_naturality_right c _ _ f := by
    rw [← cancel_epi (e c _).hom, ← Category.assoc, ← hr]
    simp
  δₗ_associativity c c' d := by
    rw [← cancel_epi (e (c ⊗ c') d).hom, reassoc_of% ha c c' d]
    simp [← MonoidalLeftAction.actionHomRight_comp]
  δₗ_unitality_inv d := by
    rw [← cancel_epi (λₗ[C] (F.obj d)).hom, Iso.hom_inv_id, hu]
    simp [← Functor.map_comp_assoc]
  μₗ_comp_δₗ c d := (e c d).hom_inv_id
  δₗ_comp_μₗ c d := (e c d).inv_hom_id

/-- A functor with natural coherent lineator isomorphisms is linear over the right action. -/
@[instance_reducible]
def rightLinearOfIso {C D D' : Type*} [Category C] [MonoidalCategory C] [Category D] [Category D']
    [MonoidalRightAction C D] [MonoidalRightAction C D'] {F : D ⥤ D'}
    (e : ∀ (d : D) (c : C), F.obj d ⊙ᵣ c ≅ F.obj (d ⊙ᵣ c))
    (hr : ∀ (d : D) {c c' : C} (f : c ⟶ c'),
      F.obj d ⊴ᵣ f ≫ (e d c').hom = (e d c).hom ≫ F.map (d ⊴ᵣ f))
    (hl : ∀ {d d' : D} (f : d ⟶ d') (c : C),
      F.map f ⊵ᵣ c ≫ (e d' c).hom = (e d c).hom ≫ F.map (f ⊵ᵣ c))
    (ha : ∀ (d : D) (c c' : C), (e d (c ⊗ c')).hom ≫ F.map (αᵣ d c c').hom =
      (αᵣ (F.obj d) c c').hom ≫ (e d c).hom ⊵ᵣ c' ≫ (e (d ⊙ᵣ c) c').hom)
    (hu : ∀ d : D, (ρᵣ (F.obj d)).hom = (e d (𝟙_ C)).hom ≫ F.map (ρᵣ d).hom) :
    F.RightLinear C where
  μᵣ d c := (e d c).hom
  δᵣ d c := (e d c).inv
  μᵣ_naturality_right := hr
  μᵣ_naturality_left := hl
  μᵣ_associativity := ha
  μᵣ_unitality := hu
  δᵣ_naturality_right d _ _ f := by
    rw [← cancel_epi (e d _).hom, ← Category.assoc, ← hr]
    simp
  δᵣ_naturality_left f c := by
    rw [← cancel_epi (e _ c).hom, ← Category.assoc, ← hl]
    simp
  δᵣ_associativity d c c' := by
    rw [← cancel_epi (e d (c ⊗ c')).hom, reassoc_of% ha d c c']
    simp [← MonoidalRightAction.comp_actionHomLeft]
  δᵣ_unitality_inv d := by
    rw [← cancel_epi (ρᵣ[C] (F.obj d)).hom, Iso.hom_inv_id, hu]
    simp [← Functor.map_comp_assoc]
  μᵣ_comp_δᵣ d c := (e d c).hom_inv_id
  δᵣ_comp_μᵣ d c := (e d c).inv_hom_id

end Canon

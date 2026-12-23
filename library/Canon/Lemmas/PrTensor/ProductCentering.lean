/-
Functors of two variables with values in a monoidal category: a morphism conjugated into the
image of a pair, and cancellation of an object isomorphic to the unit.
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Steps for the product of centered structures

Generic steps of the proofs that the product of the identity centered bimodule categories of
two central algebras is the identity centered bimodule category of their product, and that a
twist of the latter is not.

* `PrTensorLemmas.curry_map_app_comp_map`: a functor of two variables on a pair of morphisms,
  one variable at a time.
* `PrTensorLemmas.eq_of_whiskerRight_hom_comp_eq`: a morphism `w ⊗ t ⟶ t ⊗ w` that an
  isomorphism `s ≅ w` conjugates into a composite through the image of a pair of morphisms
  is that composite conjugated back.
* `PrTensorLemmas.eq_id_of_whiskerRight_eq_id`: an endomorphism that becomes the identity
  after tensoring with an object isomorphic to the unit object is the identity.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {E : Type u₃} [Category.{v₃} E] (F : C₁ × C₂ ⥤ E)

/-- A functor of two variables applied to a morphism in the first variable and then to one
in the second is the functor applied to the pair. -/
theorem curry_map_app_comp_map {x x' : C₁} {y y' : C₂} (f : x ⟶ x') (g : y ⟶ y') :
    ((Functor.curry.obj F).map f).app y ≫ ((Functor.curry.obj F).obj x').map g =
      F.map (Prod.mkHom f g) := by
  simp [← Functor.map_comp]

variable [MonoidalCategory E]

/-- A morphism `β : w ⊗ t ⟶ t ⊗ w` that an isomorphism `i : s ≅ w` conjugates into a
composite through the image under a functor of two variables `F` of a pair of morphisms is
that composite conjugated back, with `F` applied one variable at a time. -/
theorem eq_of_whiskerRight_hom_comp_eq {a b : C₁ × C₂} {w s t : E}
    (i : s ≅ w) (β : w ⊗ t ⟶ t ⊗ w) (mu : s ⊗ t ⟶ F.obj a) (f : a.1 ⟶ b.1) (f' : a.2 ⟶ b.2)
    (de : F.obj b ⟶ t ⊗ s)
    (h : (i.hom ▷ t) ≫ β = mu ≫ F.map (Prod.mkHom f f') ≫ de ≫ (t ◁ i.hom)) :
    β = (i.inv ▷ t) ≫ mu ≫ ((Functor.curry.obj F).map f).app a.2 ≫
      ((Functor.curry.obj F).obj b.1).map f' ≫ de ≫ (t ◁ i.hom) := by
  rw [reassoc_of% curry_map_app_comp_map F f f', ← h, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

omit F in
/-- An endomorphism `t` of an object of a monoidal category that becomes the identity after
tensoring with an object isomorphic to the unit object is the identity. -/
theorem eq_id_of_whiskerRight_eq_id {w u : E} (t : w ⟶ w) (i : 𝟙_ E ≅ u)
    (h : t ▷ u = 𝟙 (w ⊗ u)) : t = 𝟙 w := by
  have h1 := whisker_exchange t i.inv
  rw [h, Category.id_comp] at h1
  have h2 : t ▷ 𝟙_ E = 𝟙 (w ⊗ 𝟙_ E) :=
    (cancel_epi (w ◁ i.inv)).1 (h1.trans (Category.comp_id _).symm)
  have h3 := rightUnitor_naturality t
  rw [h2, Category.id_comp] at h3
  exact (cancel_epi (ρ_ w).hom).1 (h3.symm.trans (Category.comp_id _).symm)

end PrTensorLemmas

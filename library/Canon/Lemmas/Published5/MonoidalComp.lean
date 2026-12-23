/-
Monoidal structures on a functor from lax monoidal structures on its composite.
-/
import Canon.Lemmas.Published5.MonoidalExt
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Monoidal functors to a category of modules

A functor `F : C ⥤ M` followed by a faithful lax monoidal functor `U : M ⥤ D`, such as the one that
forgets the action on a module, may be lax monoidal without `F` being known to be monoidal. When
isomorphisms `𝟙 ≅ F 𝟙` and `F X ⊗ F Y ≅ F (X ⊗ Y)` lie over the structure morphisms of `U` and of
the composite, they make `F` monoidal.

* `Published5.coreMonoidalOfComp`: this monoidal structure.
* `Published5.existsUnique_monoidal`: it is the only one over that of the composite.
* `Published5.modIsoMk`: isomorphisms of modules from isomorphisms of the underlying objects.
-/

namespace Published5

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal

/-- A morphism into a finite direct sum followed by a morphism out of it is the sum over the
summands. -/
theorem lift_desc {C J : Type*} [Category* C] [Preadditive C] [Fintype J] {f : J → C}
    [HasBiproduct f] {X Y : C} (a : ∀ j, X ⟶ f j) (b : ∀ j, f j ⟶ Y) :
    biproduct.lift a ≫ biproduct.desc b = ∑ j, a j ≫ b j := by
  have := congrArg (fun t => biproduct.lift a ≫ t ≫ biproduct.desc b)
    (IsBilimit.total (biproduct.isBilimit f))
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this.symm

/-- An isomorphism followed by its inverse cancels inside a composite. -/
theorem comp_hom_comp_inv_comp {D : Type*} [Category* D] {A B E Z : D} (f : A ≅ B) (a : Z ⟶ A)
    (b : A ⟶ E) : (a ≫ f.hom) ≫ f.inv ≫ b = a ≫ b := by
  simp

/-- A morphism is a split epimorphism when its composite with an isomorphism has a section. -/
theorem isSplitEpi_of_comp_hom {D : Type*} [Category* D] {A B E : D} {p : A ⟶ B} (f : B ≅ E)
    {q : A ⟶ E} (hq : p ≫ f.hom = q) {s : E ⟶ A} (hs : s ≫ q = 𝟙 E) : IsSplitEpi p :=
  ⟨⟨f.hom ≫ s, by
    rw [← cancel_mono f.hom, Category.assoc, Category.assoc, hq, hs, Category.comp_id,
      Category.id_comp]⟩⟩

/-- An isomorphism of the underlying objects that commutes with the actions, as an isomorphism of
modules. -/
def modIsoMk {D : Type*} [Category* D] [MonoidalCategory D] {A : D} [MonObj A] {M N : Mod D A}
    (f : M.X ≅ N.X) (hf : ModObj.smul (M := A) (X := M.X) ≫ f.hom =
      A ◁ f.hom ≫ ModObj.smul (M := A) (X := N.X)) : M ≅ N where
  hom := Mod.Hom.mk' f.hom hf
  inv := Mod.Hom.mk' f.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, hf]
    exact (whiskerLeft_inv_hom_assoc A f _).symm)
  hom_inv_id := Mod.hom_ext _ _ f.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ f.inv_hom_id

section

variable {C M D : Type*} [Category* C] [Category* M] [Category* D] [MonoidalCategory C]
  [MonoidalCategory M] [MonoidalCategory D]

/-- Isomorphisms `u : 𝟙 ≅ F 𝟙` and `t : F X ⊗ F Y ≅ F (X ⊗ Y)` that a faithful lax monoidal functor
`U` carries to the structure morphisms of the lax monoidal functor `F ⋙ U` make `F` monoidal, if the
structure morphisms of `U` between values of `F` are split epimorphisms. -/
def coreMonoidalOfComp (F : C ⥤ M) (U : M ⥤ D) [U.Faithful] [U.LaxMonoidal] [(F ⋙ U).LaxMonoidal]
    (u : 𝟙_ M ≅ F.obj (𝟙_ C)) (t : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hu : ε U ≫ U.map u.hom = ε (F ⋙ U))
    (ht : ∀ X Y, μ U (F.obj X) (F.obj Y) ≫ U.map (t X Y).hom = μ (F ⋙ U) X Y)
    (hs : ∀ X Y, IsSplitEpi (μ U (F.obj X) (F.obj Y))) : F.CoreMonoidal where
  εIso := u
  μIso := t
  μIso_hom_natural_left {X Y} f Z := U.map_injective <| by
    have h1 := μ_natural_left (F ⋙ U) f Z
    rw [← cancel_epi (μ U (F.obj X) (F.obj Z)), U.map_comp, U.map_comp, ← μ_natural_left_assoc,
      ht, reassoc_of% ht]
    exact h1
  μIso_hom_natural_right {X Y} Z f := U.map_injective <| by
    have h1 := μ_natural_right (F ⋙ U) Z f
    rw [← cancel_epi (μ U (F.obj Z) (F.obj X)), U.map_comp, U.map_comp, ← μ_natural_right_assoc,
      ht, reassoc_of% ht]
    exact h1
  associativity X Y Z := U.map_injective <| by
    have h1 := Functor.LaxMonoidal.associativity (F ⋙ U) X Y Z
    have : Epi (μ U (F.obj X) (F.obj Y) ▷ U.obj (F.obj Z)) :=
      inferInstanceAs (Epi ((tensorRight _).map _))
    have : Epi (μ U (F.obj X ⊗ F.obj Y) (F.obj Z)) := by
      have h3 : μ U (F.obj X ⊗ F.obj Y) (F.obj Z) = U.map (t X Y).hom ▷ U.obj (F.obj Z) ≫
          μ U (F.obj (X ⊗ Y)) (F.obj Z) ≫ U.map ((t X Y).inv ▷ F.obj Z) := by
        simp [← U.map_comp]
      rw [h3]
      infer_instance
    rw [← cancel_epi (μ U (F.obj X ⊗ F.obj Y) (F.obj Z)),
      ← cancel_epi (μ U (F.obj X) (F.obj Y) ▷ U.obj (F.obj Z))]
    simp only [U.map_comp]
    rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_left_assoc, reassoc_of% ht,
      ← comp_whiskerRight_assoc, ht, ← μ_natural_right_assoc, ht, ← whiskerLeft_comp_assoc, ht]
    exact h1
  left_unitality X := U.map_injective <| by
    have h1 := Functor.LaxMonoidal.left_unitality (F ⋙ U) X
    have h2 := Functor.LaxMonoidal.left_unitality U (F.obj X)
    have : IsIso (ε U ▷ U.obj (F.obj X) ≫ μ U (𝟙_ M) (F.obj X)) := by
      have h3 : ε U ▷ U.obj (F.obj X) ≫ μ U (𝟙_ M) (F.obj X) =
          (λ_ _).hom ≫ U.map (λ_ (F.obj X)).inv := by
        simp [← U.map_comp]
      rw [h3]
      infer_instance
    rw [← cancel_epi (ε U ▷ U.obj (F.obj X) ≫ μ U (𝟙_ M) (F.obj X)), Category.assoc, ← h2]
    simp only [U.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, reassoc_of% ht, ← comp_whiskerRight_assoc, hu]
    exact h1
  right_unitality X := U.map_injective <| by
    have h1 := Functor.LaxMonoidal.right_unitality (F ⋙ U) X
    have h2 := Functor.LaxMonoidal.right_unitality U (F.obj X)
    have : IsIso (U.obj (F.obj X) ◁ ε U ≫ μ U (F.obj X) (𝟙_ M)) := by
      have h3 : U.obj (F.obj X) ◁ ε U ≫ μ U (F.obj X) (𝟙_ M) =
          (ρ_ _).hom ≫ U.map (ρ_ (F.obj X)).inv := by
        simp [← U.map_comp]
      rw [h3]
      infer_instance
    rw [← cancel_epi (U.obj (F.obj X) ◁ ε U ≫ μ U (F.obj X) (𝟙_ M)), Category.assoc, ← h2]
    simp only [U.map_comp, Category.assoc]
    rw [← μ_natural_right_assoc, reassoc_of% ht, ← whiskerLeft_comp_assoc, hu]
    exact h1

variable {F : C ⥤ M} {U : M ⥤ D} [U.Faithful] [U.LaxMonoidal] [(F ⋙ U).LaxMonoidal]

/-- If `F 𝟙` is a unit object and `F (X ⊗ Y)` the tensor product of `F X` and `F Y`, by isomorphisms
over the structure morphisms of the lax monoidal functor `F ⋙ U`, then `F` has exactly one monoidal
structure over that of `F ⋙ U`. -/
theorem existsUnique_monoidal (hu : ∃ u : 𝟙_ M ≅ F.obj (𝟙_ C), ε U ≫ U.map u.hom = ε (F ⋙ U))
    (ht : ∀ X Y, ∃ t : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y),
      μ U (F.obj X) (F.obj Y) ≫ U.map t.hom = μ (F ⋙ U) X Y)
    (hs : ∀ X Y, IsSplitEpi (μ U (F.obj X) (F.obj Y))) :
    ∃! _ : F.Monoidal, ∀ X Y, μ U (F.obj X) (F.obj Y) ≫ U.map (μ F X Y) = μ (F ⋙ U) X Y := by
  obtain ⟨u, hu⟩ := hu
  choose t ht using ht
  refine ⟨(coreMonoidalOfComp F U u t hu ht hs).toMonoidal, ht, fun m hm => monoidal_ext fun X Y =>
    U.map_injective ?_⟩
  rw [← cancel_epi (μ U (F.obj X) (F.obj Y))]
  exact (hm X Y).trans (ht X Y).symm

/-- A monoidal structure of `F` over the tensor morphisms of `F ⋙ U` lies over its unit morphism. -/
theorem ε_comp_map_ε [F.Monoidal]
    (hu : ∃ u : 𝟙_ M ≅ F.obj (𝟙_ C), ε U ≫ U.map u.hom = ε (F ⋙ U))
    (hs : ∀ X Y, IsSplitEpi (μ U (F.obj X) (F.obj Y)))
    (h : ∀ X Y, μ U (F.obj X) (F.obj Y) ≫ U.map (μ F X Y) = μ (F ⋙ U) X Y) :
    ε U ≫ U.map (ε F) = ε (F ⋙ U) := by
  obtain ⟨u, hu⟩ := hu
  exact (congrArg (fun a => ε U ≫ U.map a) (ε_eq_of_μ_eq inferInstance (coreMonoidalOfComp F U u
    (Functor.Monoidal.μIso F) hu h hs).toMonoidal fun _ _ => rfl)).trans hu

end

end Published5

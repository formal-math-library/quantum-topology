/-
Morphisms out of images of objects of a graded category, tested on homogeneous objects.
-/
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Extending families given on homogeneous objects

Every object of a graded category is a sum of homogeneous ones, so for an additive functor `F` a
morphism out of `F X` is determined by its composites with the `F j`, `j` a morphism to `X` from
a homogeneous object, and a family `F W ⟶ F' W` on the homogeneous objects, natural inside each
degree, extends uniquely to all objects.

* `TensorCat.Grading.map_hom_ext`, `TensorCat.Grading.whiskerRight_hom_ext`,
  `TensorCat.Grading.whiskerLeft_hom_ext`, `TensorCat.Grading.map_whiskerRight_hom_ext`.
* `TensorCat.Grading.existsUnique_extension`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v' u u'

namespace TensorCat

namespace Grading

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- The identity of every object is a finite sum of morphisms through homogeneous objects. -/
theorem exists_sum_homogeneous (X : C) :
    ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (ι : ∀ i, Y i ⟶ X) (π : ∀ i, X ⟶ Y i),
      (∀ i, γ.component (g i) (Y i)) ∧ ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine ⟨n, g, Y, fun i => b.ι i ≫ e.inv, fun i => e.hom ≫ b.π i, hY, ?_⟩
  calc ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

section

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- A morphism out of the image of an object under an additive functor is determined by its
composites with the images of the morphisms from homogeneous objects. -/
theorem map_hom_ext (F : C ⥤ D) [F.Additive] {X : C} {V : D} {φ ψ : F.obj X ⟶ V}
    (h : ∀ (g : G) (W : C), γ.component g W → ∀ j : W ⟶ X, F.map j ≫ φ = F.map j ≫ ψ) :
    φ = ψ := by
  obtain ⟨n, g, Y, ι, π, hY, hs⟩ := γ.exists_sum_homogeneous X
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← F.map_id, ← hs]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc,
    h _ _ (hY _)]

/-- A family of morphisms `F W ⟶ F' W` for the homogeneous objects `W`, natural inside each
degree, extends uniquely to every object. -/
theorem existsUnique_extension (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : ∀ (g : G) (W : C), γ.component g W → (F.obj W ⟶ F'.obj W))
    (hθ : ∀ (g : G) (W W' : C) (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W'),
      F.map f ≫ θ g W' hW' = θ g W hW ≫ F'.map f) (X : C) :
    ∃! φ : F.obj X ⟶ F'.obj X, ∀ (g : G) (W : C) (hW : γ.component g W) (j : W ⟶ X),
      F.map j ≫ φ = θ g W hW ≫ F'.map j := by
  obtain ⟨n, g, Y, ι, π, hY, hs⟩ := γ.exists_sum_homogeneous X
  refine ⟨∑ i, F.map (π i) ≫ θ (g i) (Y i) (hY i) ≫ F'.map (ι i), ?_, ?_⟩
  · intro a W hW j
    calc F.map j ≫ ∑ i, F.map (π i) ≫ θ (g i) (Y i) (hY i) ≫ F'.map (ι i)
        = ∑ i, θ a W hW ≫ F'.map (j ≫ π i ≫ ι i) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← F.map_comp_assoc]
          by_cases hi : a = g i
          · subst hi
            rw [reassoc_of% hθ (g i) W (Y i) hW (hY i) (j ≫ π i), ← F'.map_comp, Category.assoc]
          · rw [← Category.assoc j (π i), γ.eq_zero_of_ne hi hW (hY i) (j ≫ π i)]
            simp
      _ = θ a W hW ≫ F'.map j := by
          rw [← Preadditive.comp_sum, ← F'.map_sum, ← Preadditive.comp_sum, hs,
            Category.comp_id]
  · intro φ hφ
    rw [← Category.id_comp φ, ← F.map_id, ← hs]
    simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc,
      hφ _ _ (hY _)]

end

/-- A morphism out of `X ⊗ Y` is determined by its composites with the `j ▷ Y` for the morphisms
`j` from homogeneous objects to `X`. -/
theorem whiskerRight_hom_ext {X Y V : C} {φ ψ : X ⊗ Y ⟶ V}
    (h : ∀ (g : G) (W : C), γ.component g W → ∀ j : W ⟶ X, j ▷ Y ≫ φ = j ▷ Y ≫ ψ) :
    φ = ψ :=
  haveI := γ.monoidalPreadditive
  γ.map_hom_ext (tensorRight Y) h

/-- A morphism out of `Y ⊗ X` is determined by its composites with the `Y ◁ j` for the morphisms
`j` from homogeneous objects to `X`. -/
theorem whiskerLeft_hom_ext {X Y V : C} {φ ψ : Y ⊗ X ⟶ V}
    (h : ∀ (g : G) (W : C), γ.component g W → ∀ j : W ⟶ X, Y ◁ j ≫ φ = Y ◁ j ≫ ψ) :
    φ = ψ :=
  haveI := γ.monoidalPreadditive
  γ.map_hom_ext (tensorLeft Y) h

/-- A morphism out of `F X ⊗ Y`, for an additive functor `F`, is determined by its composites
with the `F j ▷ Y`. -/
theorem map_whiskerRight_hom_ext (F : C ⥤ C) [F.Additive] {X Y V : C} {φ ψ : F.obj X ⊗ Y ⟶ V}
    (h : ∀ (g : G) (W : C), γ.component g W → ∀ j : W ⟶ X,
      F.map j ▷ Y ≫ φ = F.map j ▷ Y ≫ ψ) :
    φ = ψ :=
  haveI := γ.monoidalPreadditive
  γ.map_hom_ext (F ⋙ tensorRight Y) h

end Grading

end TensorCat

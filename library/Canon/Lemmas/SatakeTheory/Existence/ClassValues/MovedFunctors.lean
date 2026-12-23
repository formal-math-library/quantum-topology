import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Functors moved along transformations below them

In a category cofibred in groupoids over another one a functor moves along every natural
transformation out of its image: there is a functor over the end of the transformation, and a
natural transformation to it.

## Main results

* `SatakeTheory.exists_movedFunctor`
-/

open CategoryTheory

namespace SatakeTheory

variable {C D J : Type*} [Category* C] [Category* D] [Category* J] {q : C ⥤ D}

/-- **A functor moves along every natural transformation out of its image**, when maps out of images
of objects lift and every map factors uniquely through every other one as it does below. -/
theorem exists_movedFunctor
    (hlift : ∀ (a : C) {d : D} (f : q.obj a ⟶ d), ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
      q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
    (Z : J ⥤ C) {F : J ⥤ D} (γ : Z ⋙ q ⟶ F) :
    ∃ (P : J ⥤ C) (h : P ⋙ q = F) (m : Z ⟶ P),
      ∀ j, q.map (m.app j) = γ.app j ≫ eqToHom (Functor.congr_obj h j).symm := by
  choose b φ hφ using fun j => hlift (Z.obj j) (γ.app j)
  have hb (j) : q.obj (b j) = F.obj j := IsHomLift.codomain_eq q (γ.app j) (φ j)
  have hq (j) : q.map (φ j) = γ.app j ≫ eqToHom (hb j).symm := by
    have := IsHomLift.fac' q (γ.app j) (φ j)
    simpa using this
  choose χ hχ huniq using fun {i j : J} (u : i ⟶ j) => hfac (φ i) (Z.map u ≫ φ j)
    (eqToHom (hb i) ≫ F.map u ≫ eqToHom (hb j).symm) (by
      have := γ.naturality u
      simp only [Functor.comp_map] at this
      simp [hq, reassoc_of% this])
  refine ⟨{ obj := b, map := χ, map_id := fun i => ?_, map_comp := fun {i j l} u v => ?_ },
    Functor.ext hb fun i j u => (hχ u).1, { app := φ, naturality := fun {i j} u => (hχ u).2.symm },
    hq⟩
  · exact (huniq (𝟙 i) (𝟙 _) ⟨by simp, by simp⟩).symm
  · refine (huniq (u ≫ v) _ ⟨by simp [(hχ u).1, (hχ v).1], ?_⟩).symm
    rw [← Category.assoc, (hχ u).2, Category.assoc, (hχ v).2, Z.map_comp, Category.assoc]

end SatakeTheory

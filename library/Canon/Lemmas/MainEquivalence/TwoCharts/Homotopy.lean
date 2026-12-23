import Mathlib.CategoryTheory.EqToHom

/-!
# Functors with a homotopy

A path from a composite of two functors to the identity of a category consists of a functor to
another category, with two functors back. If the constant paths are given by a functor that is
surjective on maps, the first one of the two functors is injective on maps between objects that the
path does not move.

## Main results

* `CategoryTheory.Functor.injective_map_of_homotopy`
-/

namespace CategoryTheory.Functor

variable {B Y T : Type*} [Category* B] [Category* Y] [Category* T] {C P : Y ⥤ T} {F G : Y}
  (hF : P.obj F = C.obj F) (hG : P.obj G = C.obj G)

/-- A map whose image under a functor with a retraction is the image of another map under a second
functor. -/
theorem eq_of_map_eq {E : T ⥤ Y} (hC : C ⋙ E = 𝟭 Y) {φ ψ : F ⟶ G}
    (h : C.map ψ = eqToHom hF.symm ≫ P.map φ ≫ eqToHom hG) :
    ψ = eqToHom ((Functor.congr_obj hC F).symm.trans (congrArg E.obj hF.symm)) ≫ (P ⋙ E).map φ ≫
      eqToHom ((congrArg E.obj hG).trans (Functor.congr_obj hC G)) := by
  have h₁ := Functor.congr_hom hC ψ
  rw [comp_map, h, map_comp, map_comp, eqToHom_map, eqToHom_map, Functor.id_map] at h₁
  rw [← cancel_mono (eqToHom (Functor.congr_obj hC G).symm),
    ← cancel_epi (eqToHom (Functor.congr_obj hC F)), ← h₁]
  simp

include hF hG

/-- **A functor with a homotopy** from a factorisation through it to the identity is injective on
maps between objects that the homotopy does not move. -/
theorem injective_map_of_homotopy {Q : Y ⥤ B} {I : B ⥤ Y} {E₀ E₁ : T ⥤ Y} (hC₀ : C ⋙ E₀ = 𝟭 Y)
    (hC₁ : C ⋙ E₁ = 𝟭 Y) (hP₀ : P ⋙ E₀ = Q ⋙ I) (hP₁ : P ⋙ E₁ = 𝟭 Y)
    (hC : Function.Surjective (C.map : (F ⟶ G) → _)) :
    Function.Injective (Q.map : (F ⟶ G) → _) := fun φ ψ h => by
  obtain ⟨φ', hφ⟩ := hC (eqToHom hF.symm ≫ P.map φ ≫ eqToHom hG)
  obtain ⟨ψ', hψ⟩ := hC (eqToHom hF.symm ≫ P.map ψ ≫ eqToHom hG)
  have h₁ {φ φ' : F ⟶ G} (h : C.map φ' = eqToHom hF.symm ≫ P.map φ ≫ eqToHom hG) : φ' = φ := by
    rw [eq_of_map_eq hF hG hC₁ h, Functor.congr_hom hP₁ φ]
    simp
  rw [← h₁ hφ, ← h₁ hψ, eq_of_map_eq hF hG hC₀ hφ, eq_of_map_eq hF hG hC₀ hψ,
    Functor.congr_hom hP₀ φ, Functor.congr_hom hP₀ ψ, comp_map, comp_map, h]

end CategoryTheory.Functor

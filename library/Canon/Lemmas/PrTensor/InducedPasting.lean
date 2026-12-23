/-
Pasting of commuting squares along a composite of two functors.
-/
import Mathlib.CategoryTheory.Functor.Category

/-!
# Pasting squares along a composite of two functors

Two diagram chases in an arbitrary category, used to compose the comparison isomorphisms of
functors induced on composites of centered bimodule categories.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace PrTensorLemmas

open CategoryTheory

variable {𝒬 : Type u₁} [Category.{v₁} 𝒬] {𝒬' : Type u₂} [Category.{v₂} 𝒬'] {𝒬'' : Type u₃}
  [Category.{v₃} 𝒬''] (K : 𝒬 ⥤ 𝒬') (K' : 𝒬' ⥤ 𝒬'')

/-- Pasting of two squares along a pair of functors `K`, `K'`: if a square over `K` with
sides `e₁`, `e₂` commutes, a square over `K'` with sides `e₄'`, `e₃'` commutes, and the sides
over `K'` are natural for the maps `u` and `v`, then the square over the composite functor
with sides `K' e₁ ≫ e₁'` and `K' e₂ ≫ e₂'` commutes. -/
theorem comp_induced_square {X₁ X₂ : 𝒬} {Y₁ Y₂ Y₃ Y₄ : 𝒬'} {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ : 𝒬''}
    (b : X₁ ⟶ X₂) (e₁ : K.obj X₁ ⟶ Y₁) (e₂ : K.obj X₂ ⟶ Y₂) (u : Y₂ ⟶ Y₃) (v : Y₁ ⟶ Y₄)
    (b' : Y₄ ⟶ Y₃) (e₁' : K'.obj Y₁ ⟶ Z₁) (e₂' : K'.obj Y₂ ⟶ Z₂) (e₃' : K'.obj Y₃ ⟶ Z₃)
    (e₄' : K'.obj Y₄ ⟶ Z₄) (u' : Z₂ ⟶ Z₃) (w : Z₃ ⟶ Z₅) (v' : Z₁ ⟶ Z₄) (w' : Z₄ ⟶ Z₆)
    (b'' : Z₆ ⟶ Z₅) (h : K.map b ≫ e₂ ≫ u = e₁ ≫ v ≫ b')
    (hu : K'.map u ≫ e₃' = e₂' ≫ u') (hv : K'.map v ≫ e₄' = e₁' ≫ v')
    (h' : K'.map b' ≫ e₃' ≫ w = e₄' ≫ w' ≫ b'') :
    K'.map (K.map b) ≫ (K'.map e₂ ≫ e₂') ≫ u' ≫ w =
      (K'.map e₁ ≫ e₁') ≫ (v' ≫ w') ≫ b'' := by
  simp only [Category.assoc]
  rw [← reassoc_of% hu, ← K'.map_comp_assoc, ← K'.map_comp_assoc, Category.assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [h', reassoc_of% hv]

/-- Pasting of two squares with lineators along a pair of functors `K`, `K'`: the square
over `K` has the lineator `d` of `K` on one side and two maps `v`, `u` on the other, the
square over `K'` has the lineator `d₂'` of `K'`; the lineator of the composite is
`K' d ≫ d'`, where `d'` is natural for the map `a` (`hδ`), and the sides over `K'` are
natural for `u` and `v`. -/
theorem comp_induced_lineator {X₁ X₂ : 𝒬} {Y₁ Y₂ Y₂' Y₄ Y₅ : 𝒬'}
    {Z₁ Z₂ Z₂' Z₂'' Z₄ Z₅ Z₆ Z₇ Z₈ : 𝒬''}
    (l : X₁ ⟶ X₂) (d : K.obj X₂ ⟶ Y₂) (a : Y₂ ⟶ Y₂') (e₁ : K.obj X₁ ⟶ Y₁) (v : Y₁ ⟶ Y₄)
    (u : Y₄ ⟶ Y₅) (l' : Y₅ ⟶ Y₂')
    (d' : K'.obj Y₂ ⟶ Z₂) (a₁ : Z₂ ⟶ Z₂') (d₂' : K'.obj Y₂' ⟶ Z₂') (a₂ : Z₂' ⟶ Z₂'')
    (e₁' : K'.obj Y₁ ⟶ Z₁) (e₄' : K'.obj Y₄ ⟶ Z₄) (e₅' : K'.obj Y₅ ⟶ Z₅)
    (v' : Z₁ ⟶ Z₄) (u' : Z₄ ⟶ Z₅) (wF : Z₅ ⟶ Z₆) (wG : Z₆ ⟶ Z₇) (l'' : Z₇ ⟶ Z₂'')
    (wF₂ : Z₄ ⟶ Z₈) (u₂' : Z₈ ⟶ Z₆)
    (h : K.map l ≫ d ≫ a = e₁ ≫ v ≫ u ≫ l')
    (hδ : d' ≫ a₁ = K'.map a ≫ d₂')
    (h' : K'.map l' ≫ d₂' ≫ a₂ = e₅' ≫ wF ≫ wG ≫ l'')
    (hu : K'.map u ≫ e₅' = e₄' ≫ u') (hv : K'.map v ≫ e₄' = e₁' ≫ v')
    (hx : u' ≫ wF = wF₂ ≫ u₂') :
    K'.map (K.map l) ≫ (K'.map d ≫ d') ≫ a₁ ≫ a₂ =
      (K'.map e₁ ≫ e₁') ≫ (v' ≫ wF₂) ≫ (u₂' ≫ wG) ≫ l'' := by
  simp only [Category.assoc]
  rw [reassoc_of% hδ, ← K'.map_comp_assoc, ← K'.map_comp_assoc, Category.assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [h', reassoc_of% hu, reassoc_of% hv, reassoc_of% hx]

end PrTensorLemmas

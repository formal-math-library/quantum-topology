/-
Two families of isomorphisms to the same objects that are natural for the same morphisms
give a natural family of isomorphisms between their sources.
-/
import Mathlib.CategoryTheory.Iso

/-!
# Squares of isomorphisms

* `PrTensorLemmas.comp_trans_symm_hom_eq`: if `e₁ : X ≅ T`, `e₂ : X' ≅ T'` intertwine
  `h : X ⟶ X'` with `t : T ⟶ T'`, and `e₁' : Y ≅ T`, `e₂' : Y' ≅ T'` intertwine
  `h' : Y ⟶ Y'` with the same `t`, then `e₁ ≪≫ e₁'.symm` and `e₂ ≪≫ e₂'.symm` intertwine
  `h` with `h'`.
* `PrTensorLemmas.comp_trans_symm_hom_eq_of_comp`: the same when the two squares are only
  known after composition with a split monomorphism.
-/

namespace PrTensorLemmas

open CategoryTheory

universe v u

variable {L : Type u} [Category.{v} L]

/-- Two squares of isomorphisms over the same morphism `t` compose to a square between their
sources. -/
theorem comp_trans_symm_hom_eq {X X' Y Y' T T' : L} (h : X ⟶ X') (h' : Y ⟶ Y') (t : T ⟶ T')
    (e₁ : X ≅ T) (e₂ : X' ≅ T') (e₁' : Y ≅ T) (e₂' : Y' ≅ T')
    (w : h ≫ e₂.hom = e₁.hom ≫ t) (w' : h' ≫ e₂'.hom = e₁'.hom ≫ t) :
    h ≫ (e₂ ≪≫ e₂'.symm).hom = (e₁ ≪≫ e₁'.symm).hom ≫ h' := by
  have w'' : t ≫ e₂'.inv = e₁'.inv ≫ h' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← w', Category.assoc, e₂'.hom_inv_id,
      Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, w, Category.assoc, w'']

/-- Two squares of isomorphisms that agree after composition with a morphism `x` that has a
retraction `x'` compose to a square between their sources. -/
theorem comp_trans_symm_hom_eq_of_comp {X X' Y Y' T T' S : L} (h : X ⟶ X') (h' : Y ⟶ Y')
    (e₁ : X ≅ T) (e₂ : X' ≅ T') (e₁' : Y ≅ T) (e₂' : Y' ≅ T') (x : T' ⟶ S) (x' : S ⟶ T')
    (y : T ⟶ S) (hx : x ≫ x' = 𝟙 T') (w : h ≫ e₂.hom ≫ x = e₁.hom ≫ y)
    (w' : h' ≫ e₂'.hom ≫ x = e₁'.hom ≫ y) :
    h ≫ (e₂ ≪≫ e₂'.symm).hom = (e₁ ≪≫ e₁'.symm).hom ≫ h' := by
  refine comp_trans_symm_hom_eq h h' (y ≫ x') e₁ e₂ e₁' e₂' ?_ ?_
  · rw [← Category.assoc, ← w, Category.assoc, Category.assoc, hx, Category.comp_id]
  · rw [← Category.assoc, ← w', Category.assoc, Category.assoc, hx, Category.comp_id]

end PrTensorLemmas

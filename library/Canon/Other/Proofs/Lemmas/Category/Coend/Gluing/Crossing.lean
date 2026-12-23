import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra

/-!
# Crossings of coend algebras

The linked and nested crossings are determined by their components, and in a symmetric category
both are the symmetry of the two pairs.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] {F : CoendAlgebra C}

/-- There is at most one linked crossing. -/
theorem IsLinkedCrossing.unique {L L' : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (h : IsLinkedCrossing F L)
    (h' : IsLinkedCrossing F L') : L = L' :=
  Iso.ext (F.tensor_hom_ext _ _ fun V W _ _ => (h W V).trans (h' W V).symm)

/-- There is at most one nested crossing. -/
theorem IsNestedCrossing.unique {L L' : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (h : IsNestedCrossing F L)
    (h' : IsNestedCrossing F L') : L = L' :=
  Iso.ext (F.tensor_hom_ext _ _ fun V W _ _ => (h W V).trans (h' W V).symm)

end Braided

section Symmetric

variable [SymmetricCategory C] (V W : C) [HasRightDual V] [HasRightDual W]

theorem braiding_inv_eq_hom (X Y : C) : (β_ X Y).inv = (β_ Y X).hom :=
  (SymmetricCategory.braiding_swap_eq_inv_braiding X Y).symm

/-- In a symmetric category the nested component is the symmetry. -/
theorem nestedComponent_hom_eq_braiding :
    (nestedComponent V W).hom = (β_ ((Wᘁ : C) ⊗ W) ((Vᘁ : C) ⊗ V)).hom := by
  simp only [nestedComponent, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    braiding_inv_eq_hom]
  rw [BraidedCategory.braiding_tensor_right_hom]

/-- In a symmetric category the linked component is the symmetry. -/
theorem linkedComponent_hom_eq_braiding :
    (linkedComponent V W).hom = (β_ ((Wᘁ : C) ⊗ W) ((Vᘁ : C) ⊗ V)).hom := by
  simp only [linkedComponent, tensorμ, tensorδ, braiding_inv_eq_hom, tensorHom_def]
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_left_hom]
  calc
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ (β_ W (Vᘁ : C)).hom ▷ V ⊗≫
        ((β_ (Wᘁ : C) (Vᘁ : C)).hom ▷ (W ⊗ V) ≫ ((Vᘁ : C) ⊗ (Wᘁ : C)) ◁ (β_ W V).hom) ⊗≫
          (Vᘁ : C) ◁ (β_ (Wᘁ : C) V).hom ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

variable (F : CoendAlgebra C)

/-- In a symmetric category the symmetry is the linked crossing. -/
theorem isLinkedCrossing_braiding : IsLinkedCrossing F (β_ F.pt F.pt) := fun V W _ _ => by
  rw [linkedComponent_hom_eq_braiding]
  exact BraidedCategory.braiding_naturality (F.ι W) (F.ι V)

/-- In a symmetric category the symmetry is the nested crossing. -/
theorem isNestedCrossing_braiding : IsNestedCrossing F (β_ F.pt F.pt) := fun V W _ _ => by
  rw [nestedComponent_hom_eq_braiding]
  exact BraidedCategory.braiding_naturality (F.ι W) (F.ι V)

end Symmetric

end Canon

end

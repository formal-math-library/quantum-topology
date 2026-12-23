/-
Balanced functors are functors with loops.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic
import Canon.Lemmas.Supplements.AnnulusCategory.LoopedFunctor

/-!
# Balanced functors are functors with loops

The disc `Y` goes to the other side of `X`, and back again.
-/

open CategoryTheory MonoidalCategory

namespace Supplements.Loops

variable {A L : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* L]

/-- A balanced functor is a functor with loops. -/
def LoopedFunctor.ofBalancing {G : A ⥤ L} {t : ∀ X Y : A, G.obj (X ⊗ Y) ≅ G.obj (Y ⊗ X)}
    (h : IsAnnulusBalancing G t) : LoopedFunctor A L where
  functor := G
  loop X Y := t X Y ≪≫ G.mapIso (β_ X Y).symm
  loop_left {X X'} f Y := by
    have e := h.naturality f (𝟙 Y)
    rw [tensorHom_id, id_tensorHom] at e
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% e, ← G.map_comp, ← G.map_comp, BraidedCategory.braiding_inv_naturality_right]
  loop_right X {Y Y'} g := by
    have e := h.naturality (𝟙 X) g
    rw [tensorHom_id, id_tensorHom] at e
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% e, ← G.map_comp, ← G.map_comp, BraidedCategory.braiding_inv_naturality_left]
  loop_tensor X Y Z := by
    have hc (X Y Z : A) : (β_ (X ⊗ Y) Z).inv ≫ (cross X Y Z).hom =
        (α_ Z X Y).inv ≫ (β_ X Z).inv ▷ Y := by
      rw [Iso.inv_comp_eq, BraidedCategory.braiding_tensor_left_hom, cross_hom]
      simp
    have e := h.naturality (β_ X Z).inv (𝟙 Y)
    rw [tensorHom_id, id_tensorHom] at e
    have e₁ : (α_ Y Z X).inv ≫ ((β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X ≫ (β_ X (Y ⊗ Z)).inv =
        Y ◁ (β_ X Z).inv ≫ ((β_ (X ⊗ Z) Y).inv ≫ (cross X Z Y).hom) ≫ (α_ X Y Z).hom ≫
          X ◁ ((β_ Y Z).hom ≫ (β_ Z Y).hom) := by
      rw [hc, BraidedCategory.braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv]
      simp
    have e₁' := congrArg G.map e₁
    have hc' := congrArg G.map (hc X Y Z)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, G.map_comp, Category.assoc,
      h.tensor] at e₁' hc' ⊢
    rw [reassoc_of% hc', reassoc_of% e, e₁']

end Supplements.Loops

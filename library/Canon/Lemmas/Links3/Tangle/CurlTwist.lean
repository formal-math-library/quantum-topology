/-
Curls in braided monoidal categories with duals.
-/
import Canon.Lemmas.TensorCat.DrinfeldMorphism

/-!
# Curls in braided categories

In a braided monoidal category let `Y` be a right dual of `X`, with the evaluation
`ε : Y ⊗ X ⟶ 𝟙`.  For every morphism `e : X ⊗ Y ⟶ 𝟙` the curl of `X` that is closed with `e` is an
endomorphism `θ` of `X`, and `e` is `θ` on the factor `X`, followed by the braiding and by `ε`.
Hence, when `e` is the evaluation of a duality on the other side, `θ` followed by the Drinfeld
morphism is the isomorphism from `X` to its double dual which this duality determines.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The curl of `X` that is closed on its right by the morphism `e : X ⊗ Y ⟶ 𝟙`. -/
def curlMorphism (X Y : C) [ExactPairing X Y] (e : X ⊗ Y ⟶ 𝟙_ C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ e ≫ (ρ_ X).hom

/-- A morphism `X ⊗ Y ⟶ 𝟙` slides through the crossing with a third factor. -/
theorem braiding_whiskerRight_comp_whiskerLeft (X Y Z : C) (e : X ⊗ Y ⟶ 𝟙_ C) :
    (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ e ≫ (ρ_ Z).hom =
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom := by
  have h1 := braiding_naturality_left e Z
  have h2 := hexagon_reverse X Y Z
  have h3 : (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom =
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom := by
    rw [← cancel_mono (α_ Z X Y).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2, ← whiskerLeft_comp_assoc]
    simp
  rw [reassoc_of% h3, ← reassoc_of% h1]
  simp

/-- The curl of `X` that is closed with `e`, followed by the braiding and the evaluation of the
duality, is `e`. -/
theorem curlMorphism_whiskerRight_comp (X Y : C) [ExactPairing X Y] (e : X ⊗ Y ⟶ 𝟙_ C) :
    curlMorphism X Y e ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y = e := by
  let p := exactPairing_swap X Y
  have hη : η_ Y X = η_ X Y ≫ (β_ Y X).inv := rfl
  have hε : ε_ Y X = (β_ X Y).hom ≫ ε_ X Y := rfl
  have h : curlMorphism X Y e =
      (ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv ≫ e ▷ X ≫ (λ_ X).hom := by
    rw [curlMorphism, braiding_whiskerRight_comp_whiskerLeft, hη]
    simp
  rw [h, ← hε]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ Y X ▷ Y ⊗≫ (e ▷ (X ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ⊗≫ e := by
      rw [← whisker_exchange]
      monoidal
    _ = e := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The curl of `X` that is closed with the evaluation of a duality on the other side, followed by
the Drinfeld morphism, is the isomorphism from `X` to its double dual which this duality determines.
-/
theorem curlMorphism_comp_drinfeldMorphism [RightRigidCategory C] (X : C)
    (p : ExactPairing (Xᘁ : C) X) :
    curlMorphism X (Xᘁ : C) (@ExactPairing.evaluation _ _ _ (Xᘁ : C) X p) ≫
        TensorCat.drinfeldMorphism X = (PivotalCategoryB.isoOfLeftDualPairing p).hom := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C))
  rw [PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation,
    TensorCat.drinfeldMorphism_eq_isoOfLeftDualPairing_hom, comp_whiskerRight, Category.assoc,
    PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation]
  exact curlMorphism_whiskerRight_comp X (Xᘁ : C) _

end Published3

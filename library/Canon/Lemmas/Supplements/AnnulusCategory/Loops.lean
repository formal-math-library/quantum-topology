/-
The loop of a disc beside further discs.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Balancing
import Canon.Lemmas.Supplements.AnnulusCategory.Transformations

/-!
# Loops of a disc beside further discs

* `Supplements.besideLoop_eq`: the loop of a disc beside another one, and its turn.
* `Supplements.besideLoop_tensorUnit`: a loop beside the empty disc.
* `Supplements.whiskerLeft_besideLoop_comp_μ`, `Supplements.besideImage_besideLoop`: a loop
  beside two discs, and between them.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

namespace Supplements

variable {A D : Type*} [Category* A] [MonoidalCategory A] [Category* D]
  [MonoidalCategory D] {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}

/-- A loop with two discs beside it. -/
theorem whiskerLeft_besideLoop_comp_μ (X Y Z : A) : I.obj X ◁ besideLoop I ν Y Z ≫ μ I X (Y ⊗ Z) =
    μ I X (Y ⊗ Z) ≫ I.map (α_ X Y Z).inv ≫ besideLoop I ν (X ⊗ Y) Z ≫ I.map (α_ X Y Z).hom := by
  have h₁ : μ I X (Y ⊗ Z) ≫ I.map (α_ X Y Z).inv ≫ δ I (X ⊗ Y) Z =
      I.obj X ◁ δ I Y Z ≫ (α_ _ _ _).inv ≫ μ I X Y ▷ I.obj Z := by
    have e := Functor.OplaxMonoidal.associativity_inv I X Y Z
    rw [← cancel_mono (δ I X Y ▷ I.obj Z), ← cancel_epi (δ I X (Y ⊗ Z))]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← e]
    simp [← comp_whiskerRight]
  have h₂ : μ I (X ⊗ Y) Z ≫ I.map (α_ X Y Z).hom = δ I X Y ▷ I.obj Z ≫ (α_ _ _ _).hom ≫
      I.obj X ◁ μ I Y Z ≫ μ I X (Y ⊗ Z) := by
    rw [← Functor.LaxMonoidal.associativity I X Y Z, ← comp_whiskerRight_assoc,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  simp only [besideLoop, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₂, reassoc_of% h₁, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  simp

/-- A loop beside the empty disc. -/
theorem besideLoop_tensorUnit (X : A) :
    besideLoop I ν (𝟙_ A) X ≫ I.map (λ_ X).hom = I.map (λ_ X).hom ≫ ν.hom.app X := by
  have e := Functor.OplaxMonoidal.left_unitality_hom I X
  rw [← e, besideLoop]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

variable [BraidedCategory A]

variable (I ν) in
/-- The loop of `Y` beside `X`, as a turn of `Y` to the other side of `X`, and back again. -/
theorem besideLoop_eq (X Y : A) :
    besideLoop I ν X Y = (goRound I ν X Y).hom ≫ I.map (β_ X Y).inv := by
  simp [goRound, besideLoop]

/-- A loop between two discs. -/
theorem besideImage_besideLoop (h : AnnulusTensor.IsAnnulusAutomorphism I ν) (X Y Z : A) :
    besideImage I (besideLoop I ν X Y) Z =
      I.map ((β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫ (β_ Y (X ⊗ Z)).hom) ≫
        besideLoop I ν (X ⊗ Z) Y ≫
          I.map ((β_ (X ⊗ Z) Y).hom ≫ (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z) := by
  have e (X Y : A) : besideLoop I ν X Y = I.map (β_ Y X).inv ≫ besideImage I (ν.hom.app Y) X ≫
      I.map (β_ X Y).inv := by simp [besideLoop, besideImage, h.id_tensor]
  rw [e, e, besideImage_comp, besideImage_comp, besideImage_map, besideImage_map,
    besideImage_tensor]
  simp only [I.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc, Iso.map_inv_hom_id_assoc]

end Supplements

/-
Discs that go round the annulus make the discs a balanced functor.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic

/-!
# The discs of the annulus are balanced

For a tensor functor `I : A → D` with a loop `ν` that obeys the laws (3.4) and (3.5), the turns
`I (X ⊗ Y) ≅ I (Y ⊗ X)`, in which `Y` goes once round the annulus, make `I` a balanced functor.

* `Supplements.besideImage I f Y`: a map `f` between images of `I`, beside the image of `Y`.
* `Supplements.AnnulusTensor.IsAnnulusAutomorphism.isAnnulusBalancing_goRound`
* `Supplements.AnnulusTensor.IsAnnulusAutomorphism.printed_iff`: with the full turn on the other
  side, as it is printed in the source, the turns are coherent only if two full turns are trivial.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace Supplements

variable {A D : Type*} [Category* A] [MonoidalCategory A] [Category* D]
  [MonoidalCategory D] (I : A ⥤ D) [I.Monoidal]

/-- A map between images, beside the image of `Y`. -/
def besideImage {P P' : A} (f : I.obj P ⟶ I.obj P') (Y : A) : I.obj (P ⊗ Y) ⟶ I.obj (P' ⊗ Y) :=
  δ I P Y ≫ f ▷ I.obj Y ≫ μ I P' Y

theorem besideImage_map {P P' : A} (g : P ⟶ P') (Y : A) :
    besideImage I (I.map g) Y = I.map (g ▷ Y) := by
  simp [besideImage]

theorem besideImage_comp {P P' P'' : A} (f : I.obj P ⟶ I.obj P') (g : I.obj P' ⟶ I.obj P'')
    (Y : A) : besideImage I (f ≫ g) Y = besideImage I f Y ≫ besideImage I g Y := by
  simp [besideImage]

theorem besideImage_naturality {P P' : A} (f : I.obj P ⟶ I.obj P') {Y Y' : A} (g : Y ⟶ Y') :
    besideImage I f Y ≫ I.map (P' ◁ g) = I.map (P ◁ g) ≫ besideImage I f Y' := by
  rw [besideImage, besideImage, Category.assoc, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_right, ← whisker_exchange_assoc,
    Functor.OplaxMonoidal.δ_natural_right_assoc]

theorem besideImage_tensor {P P' : A} (f : I.obj P ⟶ I.obj P') (X Y : A) :
    besideImage I f (X ⊗ Y) = I.map (α_ P X Y).inv ≫ besideImage I (besideImage I f X) Y ≫
      I.map (α_ P' X Y).hom := by
  have h₁ := Functor.OplaxMonoidal.associativity_inv I P X Y
  have h₂ := Functor.LaxMonoidal.associativity I P' X Y
  simp only [besideImage, comp_whiskerRight, Category.assoc]
  rw [h₂, ← reassoc_of% h₁, associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [BraidedCategory A] {I}

/-- The turns make the discs of the annulus a balanced functor. -/
theorem AnnulusTensor.IsAnnulusAutomorphism.isAnnulusBalancing_goRound {ν : I ≅ I}
    (h : AnnulusTensor.IsAnnulusAutomorphism I ν) : IsAnnulusBalancing I (goRound I ν) := by
  obtain ⟨h₁, h₂⟩ := h
  have e (X Y : A) : (goRound I ν X Y).hom =
      I.map (β_ Y X).inv ≫ besideImage I (ν.hom.app Y) X := by
    simp [goRound, besideImage, h₁]
  constructor
  · intro X X' Y Y' f g
    rw [e, e]
    have h : I.map (f ⊗ₘ g) ≫ I.map (β_ Y' X').inv = I.map (β_ Y X).inv ≫ I.map (g ⊗ₘ f) := by
      rw [← I.map_comp, ← I.map_comp, BraidedCategory.braiding_inv_naturality]
    rw [reassoc_of% h, Category.assoc, tensorHom_def, I.map_comp, Category.assoc,
      ← besideImage_naturality, ← besideImage_map, ← reassoc_of% besideImage_comp, ν.hom.naturality,
      besideImage_comp, Category.assoc]
  · intro X Y Z
    let c : Y ⊗ Z ⟶ Y ⊗ Z := (β_ Y Z).hom ≫ (β_ Z Y).hom
    let l : I.obj (Y ⊗ Z) ⟶ I.obj (Y ⊗ Z) := δ I Y Z ≫ I.obj Y ◁ ν.hom.app Z ≫ μ I Y Z
    have hb : l = I.map (β_ Z Y).inv ≫ besideImage I (ν.hom.app Z) Y ≫ I.map (β_ Y Z).inv := by
      simp [l, besideImage, h₁]
    have k₁ : ν.hom.app (Y ⊗ Z) = I.map c ≫ l ≫ besideImage I (ν.hom.app Y) Z := by
      rw [h₂, I.map_comp, Category.assoc, tensorHom_def']
      simp [l, besideImage]
    have k₂ : ν.hom.app (Y ⊗ Z) = (l ≫ besideImage I (ν.hom.app Y) Z) ≫ I.map c := by
      have h' := ν.hom.naturality c
      simp only [k₁, Category.assoc, cancel_epi] at h'
      simpa only [k₁, Category.assoc] using h'
    rw [e, e, e, k₂, besideImage_comp, besideImage_comp, besideImage_map, hb, besideImage_comp,
      besideImage_comp, besideImage_map, besideImage_map, besideImage_tensor, besideImage_tensor]
    simp only [I.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
    have hn : besideImage I (besideImage I (ν.hom.app Z) Y) X = I.map ((α_ Z Y X).hom ≫
        Z ◁ (β_ Y X).hom ≫ (α_ Z X Y).inv) ≫ besideImage I (besideImage I (ν.hom.app Z) X) Y ≫
          I.map ((α_ Z X Y).hom ≫ Z ◁ (β_ Y X).inv ≫ (α_ Z Y X).inv) := by
      have e₁ (X Y : A) : besideImage I (besideImage I (ν.hom.app Z) X) Y =
          I.map (α_ Z X Y).hom ≫ besideImage I (ν.hom.app Z) (X ⊗ Y) ≫ I.map (α_ Z X Y).inv := by
        simp [besideImage_tensor]
      have e₂ := besideImage_naturality I (ν.hom.app Z) (β_ Y X).inv
      rw [e₁, e₁, I.map_comp, I.map_comp, I.map_comp, I.map_comp]
      simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
      rw [reassoc_of% e₂, ← I.map_comp_assoc (Z ◁ _), ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, I.map_id, Category.id_comp]
    have h₃ : (β_ (Y ⊗ Z) X).inv ≫ (β_ Z Y).inv ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ (β_ Y X).hom ≫
        (α_ Z X Y).inv = (α_ X Y Z).inv ≫ (β_ Z (X ⊗ Y)).inv ≫ (α_ Z X Y).inv := by
      have e₁ := BraidedCategory.braiding_inv_naturality_left (β_ Y X).hom Z
      have e₂ : (β_ Z (X ⊗ Y)).inv = (β_ Y X).inv ▷ Z ≫ (β_ Z (Y ⊗ X)).inv ≫ Z ◁ (β_ Y X).hom := by
        rw [← e₁, inv_hom_whiskerRight_assoc]
      rw [e₂]
      simp [BraidedCategory.braiding_tensor_right_inv, BraidedCategory.braiding_tensor_left_inv]
    have h₄ : (α_ Z X Y).hom ≫ Z ◁ (β_ Y X).inv ≫ (α_ Z Y X).inv ≫ (β_ Y Z).inv ▷ X =
        (β_ Y (Z ⊗ X)).inv ≫ (α_ Y Z X).inv := by
      simp [BraidedCategory.braiding_tensor_right_inv]
    rw [hn]
    have h₃' := congrArg I.map h₃
    have h₄' := congrArg I.map h₄
    simp only [I.map_comp, Category.assoc] at h₃' h₄' ⊢
    rw [reassoc_of% h₃', reassoc_of% h₄']

/-- The coherence that is printed in the source has the double braiding of `Y` and `Z` on the other
side.  The loops obey it only if the square of this double braiding is trivial in the annulus. -/
theorem AnnulusTensor.IsAnnulusAutomorphism.printed_iff {ν : I ≅ I}
    (h : AnnulusTensor.IsAnnulusAutomorphism I ν) (X Y Z : A) :
    (goRound I ν X (Y ⊗ Z)).hom ≫ I.map (((β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X) =
        I.map (α_ X Y Z).inv ≫ (goRound I ν (X ⊗ Y) Z).hom ≫ I.map (α_ Z X Y).inv ≫
          (goRound I ν (Z ⊗ X) Y).hom ≫ I.map (α_ Y Z X).inv ↔
      I.map (((β_ Y Z).hom ≫ (β_ Z Y).hom ≫ (β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X) = 𝟙 _ := by
  let r := I.map (α_ X Y Z).inv ≫ (goRound I ν (X ⊗ Y) Z).hom ≫ I.map (α_ Z X Y).inv ≫
    (goRound I ν (Z ⊗ X) Y).hom ≫ I.map (α_ Y Z X).inv
  have e : (goRound I ν X (Y ⊗ Z)).hom ≫ I.map (((β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X) =
      r ≫ I.map (((β_ Y Z).hom ≫ (β_ Z Y).hom ≫ (β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X) := by
    rw [h.isAnnulusBalancing_goRound.tensor]
    simp [r]
  rw [e]
  exact ⟨fun hr => (cancel_epi r).1 (hr.trans (Category.comp_id r).symm),
    fun hr => (congrArg (r ≫ ·) hr).trans (Category.comp_id r)⟩

end Supplements

end

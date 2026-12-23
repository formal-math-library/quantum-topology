/-
The discs of the annulus, with all morphisms between them.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Basic
import Canon.Lemmas.Supplements.AnnulusCategory.Transformations
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal category of the discs of the annulus

The discs of the annulus are the objects of `A`, and their morphisms are those in the category `D`
of the annulus, where a disc may go round the annulus.  They form a monoidal category, which is
dense in `D`.

* `Supplements.discMonoidal I`: the monoidal category.
* `Supplements.IsAnnulusCategory.isCocontDense_disc`: it is dense in `D`.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace Supplements

section Monoidal

variable {A D : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
  (I : A ⥤ D) [I.Monoidal]

/-- The tensor product of the discs. -/
@[instance_reducible]
def discStruct : MonoidalCategoryStruct (InducedCategory D I.obj) where
  tensorObj (X Y : A) := (X ⊗ Y : A)
  whiskerLeft (X : A) Y Y' f :=
    InducedCategory.homMk (δ I X Y ≫ I.obj X ◁ f.hom ≫ μ I X Y' : I.obj (X ⊗ Y) ⟶ I.obj (X ⊗ Y'))
  whiskerRight {X X'} f (Y : A) :=
    InducedCategory.homMk (δ I X Y ≫ f.hom ▷ I.obj Y ≫ μ I X' Y : I.obj (X ⊗ Y) ⟶ I.obj (X' ⊗ Y))
  tensorHom {X₁ Y₁ X₂ Y₂} f g := InducedCategory.homMk (δ I X₁ X₂ ≫ (f.hom ⊗ₘ g.hom) ≫ μ I Y₁ Y₂ :
    I.obj (X₁ ⊗ X₂) ⟶ I.obj (Y₁ ⊗ Y₂))
  tensorUnit := (𝟙_ A : A)
  associator (X Y Z : A) := InducedCategory.isoMk (I.mapIso (α_ X Y Z))
  leftUnitor (X : A) := InducedCategory.isoMk (I.mapIso (λ_ X))
  rightUnitor (X : A) := InducedCategory.isoMk (I.mapIso (ρ_ X))

attribute [local instance] discStruct

/-- The tensor product of the discs is that of the category of the annulus. -/
def discData : Monoidal.InducingFunctorData (inducedFunctor (D := D) I.obj) where
  μIso (X Y : A) := Functor.Monoidal.μIso I X Y
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Functor.Monoidal.εIso I
  associator_eq (X Y Z : A) := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, id_tensorHom,
      Category.assoc]
    exact Functor.Monoidal.map_associator I X Y Z
  leftUnitor_eq (X : A) := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      Category.assoc]
    exact Functor.Monoidal.map_leftUnitor I X
  rightUnitor_eq (X : A) := by
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      Category.assoc]
    exact Functor.Monoidal.map_rightUnitor I X

/-- The discs of the annulus form a monoidal category. -/
@[instance_reducible]
def discMonoidal : MonoidalCategory (InducedCategory D I.obj) :=
  Monoidal.induced (inducedFunctor I.obj) (discData I)

end Monoidal

/-- The discs, with all morphisms between them, are dense in the category of the annulus. -/
theorem IsAnnulusCategory.isCocontDense_disc {k : Type u} [Field k]
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A]
    {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} (h : IsAnnulusCategory k I ν) :
    BraidedDualizability.TensDual.IsCocontDense k (inducedFunctor (D := D) I.obj) := by
  intro L _ _ _ _ F G hF hG
  refine ⟨fun γ γ' e => h.natTrans_ext hF hG fun X => congrArg (fun t => t.app X) e, fun τ => ?_⟩
  obtain ⟨γ, hγ⟩ := h.exists_natTrans hF hG (fun X => τ.app X)
    (fun f => τ.naturality (InducedCategory.homMk (I.map f)))
    fun X Y => τ.naturality (InducedCategory.homMk (besideLoop I ν X Y))
  exact ⟨γ, NatTrans.ext (funext hγ)⟩

end Supplements

end

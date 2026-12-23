import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product

/-!
# The comparisons between the central functors of identity algebras and their products

On a product of braided tensor categories, the central functors of the identity algebras commute
with the functor on pairs on the nose, monoidally and with the half-braidings.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]

/-- A crossing of pairs followed by the comparison is the comparison followed by the pair of
crossings. -/
lemma pairCrossing_comp_μ (P : C × D ⥤ T) [P.Monoidal] (Z : DrinfeldCenter C)
    (W : DrinfeldCenter D) (p : C × D) :
    pairCrossing P Z W p ≫ μ P p (Z.1, W.1) =
      μ P (Z.1, W.1) p ≫ P.map (Prod.mkHom (Z.2.β p.1).hom (W.2.β p.2).hom) := by
  simp [pairCrossing, Category.assoc, Functor.Monoidal.δ_μ]

end

variable {k : Type w} [CommRing k]

namespace BraidedTensorCatProduct

variable {A B P : BraidedTensorCat.{w, v, u} k} (π : BraidedTensorCatProduct A B P)

/-- The pair of braidings, conjugated by the comparisons, is the braiding. -/
lemma μ_map_δ (x y : A.carrier × B.carrier) :
    μ π.box x y ≫ π.box.map (Prod.mkHom (β_ x.1 y.1).hom (β_ x.2 y.2).hom) ≫ δ π.box y x =
      (β_ (π.box.obj x) (π.box.obj y)).hom := by
  rw [← Category.assoc, π.map_braiding, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- The pair of inverse braidings, conjugated by the comparisons, is the inverse braiding. -/
lemma μ_map_inv_δ (x y : A.carrier × B.carrier) :
    μ π.box x y ≫ π.box.map (Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) ≫ δ π.box y x =
      (β_ (π.box.obj y) (π.box.obj x)).inv := by
  rw [← cancel_mono (β_ (π.box.obj y) (π.box.obj x)).hom, Iso.inv_hom_id, ← π.μ_map_δ y x]
  simp [← Functor.map_comp_assoc, prod_comp, Functor.Monoidal.μ_δ]

end BraidedTensorCatProduct

namespace BraidedTensorCatProduct

/-- The two identity algebras have the product of their braided categories as tensor product. -/
noncomputable def identitiesTensor {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) :
    TensorCatProduct (CentralAlgebra.id A).toTensorCat (CentralAlgebra.id A').toTensorCat
      (CentralAlgebra.id PA).toTensorCat :=
  π.toTensorCatProduct

/-- The central functor of an identity algebra on a first product is on the nose the pair of those
of the factors. -/
noncomputable def identitiesLeftIso {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) :
    π.box ⋙ (CentralAlgebra.id PA).leftFunctor ≅
      (CentralAlgebra.id A).leftFunctor.prod (CentralAlgebra.id A').leftFunctor ⋙
        (identitiesTensor π).box :=
  NatIso.ofComponents (fun x ↦ Iso.refl (π.box.obj x))
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- That comparison is monoidal. -/
theorem isMonoidal_identitiesLeftIso {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) : NatTrans.IsMonoidal (identitiesLeftIso π).hom := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · show ((𝟙 (𝟙_ PA.carrier) ≫ 𝟙 _) ≫ ε π.box) ≫ 𝟙 _ =
      ε π.box ≫ π.box.map ((𝟙 _ ≫ 𝟙 _, 𝟙 _ ≫ 𝟙 _) : (𝟙_ (A.carrier × A'.carrier)) ⟶ 𝟙_ _)
    simp only [Category.id_comp, Category.comp_id]
    exact ((congrArg (ε π.box ≫ ·) (π.box.map_id (𝟙_ _))).trans (Category.comp_id _)).symm
  · show ((𝟙 (π.box.obj x ⊗ π.box.obj y) ≫ 𝟙 _) ≫ μ π.box x y) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ π.box x y ≫ π.box.map
        ((𝟙 (x.1 ⊗ y.1) ≫ 𝟙 _, 𝟙 (x.2 ⊗ y.2) ≫ 𝟙 _) : x ⊗ y ⟶ x ⊗ y)
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    exact ((congrArg (μ π.box x y ≫ ·) (π.box.map_id (x ⊗ y))).trans (Category.comp_id _)).symm

/-- That comparison carries the half-braiding of a pair to the pair of half-braidings. -/
theorem identitiesLeftIso_crossing {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) (x : A.carrier × A'.carrier)
    (p : (CentralAlgebra.id A).toTensorCat.carrier × (CentralAlgebra.id A').toTensorCat.carrier) :
    (((CentralAlgebra.id PA).central.left.obj (π.box.obj x)).2.β
          ((identitiesTensor π).box.obj p)).hom ≫
        (identitiesTensor π).box.obj p ◁ (identitiesLeftIso π).hom.app x =
      (identitiesLeftIso π).hom.app x ▷ (identitiesTensor π).box.obj p ≫
        pairCrossing (identitiesTensor π).box ((CentralAlgebra.id A).central.left.obj x.1)
          ((CentralAlgebra.id A').central.left.obj x.2) p := by
  show (β_ (π.box.obj x) (π.box.obj p)).hom ≫ π.box.obj p ◁ 𝟙 (π.box.obj x) =
    𝟙 (π.box.obj x) ▷ π.box.obj p ≫ μ π.box x p ≫
      π.box.map (Prod.mkHom (β_ x.1 p.1).hom (β_ x.2 p.2).hom) ≫ δ π.box p x
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  exact (π.μ_map_δ x p).symm

/-- The central functor of an identity algebra on a second product is on the nose the pair of those
of the factors. -/
noncomputable def identitiesRightIso {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) :
    π.box ⋙ (CentralAlgebra.id PA).rightFunctor ≅
      (CentralAlgebra.id A).rightFunctor.prod (CentralAlgebra.id A').rightFunctor ⋙
        (identitiesTensor π).box :=
  NatIso.ofComponents (fun x ↦ Iso.refl (π.box.obj x))
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- That comparison is monoidal. -/
theorem isMonoidal_identitiesRightIso {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) : NatTrans.IsMonoidal (identitiesRightIso π).hom := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · show ((𝟙 (𝟙_ PA.carrier) ≫ 𝟙 _) ≫ ε π.box) ≫ 𝟙 _ =
      ε π.box ≫ π.box.map ((𝟙 _ ≫ 𝟙 _, 𝟙 _ ≫ 𝟙 _) : (𝟙_ (A.carrier × A'.carrier)) ⟶ 𝟙_ _)
    simp only [Category.id_comp, Category.comp_id]
    exact ((congrArg (ε π.box ≫ ·) (π.box.map_id (𝟙_ _))).trans (Category.comp_id _)).symm
  · show ((𝟙 (π.box.obj x ⊗ π.box.obj y) ≫ 𝟙 _) ≫ μ π.box x y) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ π.box x y ≫ π.box.map
        ((𝟙 (x.1 ⊗ y.1) ≫ 𝟙 _, 𝟙 (x.2 ⊗ y.2) ≫ 𝟙 _) : x ⊗ y ⟶ x ⊗ y)
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    exact ((congrArg (μ π.box x y ≫ ·) (π.box.map_id (x ⊗ y))).trans (Category.comp_id _)).symm

/-- That comparison carries the half-braiding of a pair to the pair of half-braidings. -/
theorem identitiesRightIso_crossing {A A' PA : BraidedTensorCat.{w, v, u} k}
    (π : BraidedTensorCatProduct A A' PA) (x : A.carrier × A'.carrier)
    (p : (CentralAlgebra.id A).toTensorCat.carrier × (CentralAlgebra.id A').toTensorCat.carrier) :
    (((CentralAlgebra.id PA).central.right.obj (π.box.obj x)).2.β
          ((identitiesTensor π).box.obj p)).hom ≫
        (identitiesTensor π).box.obj p ◁ (identitiesRightIso π).hom.app x =
      (identitiesRightIso π).hom.app x ▷ (identitiesTensor π).box.obj p ≫
        pairCrossing (identitiesTensor π).box ((CentralAlgebra.id A).central.right.obj x.1)
          ((CentralAlgebra.id A').central.right.obj x.2) p := by
  revert p
  show ∀ p : A.carrier × A'.carrier, _
  intro p
  show (β_ (π.box.obj p) (π.box.obj x)).inv ≫ π.box.obj p ◁ 𝟙 (π.box.obj x) =
    𝟙 (π.box.obj x) ▷ π.box.obj p ≫ μ π.box x p ≫
      π.box.map (Prod.mkHom (β_ p.1 x.1).inv (β_ p.2 x.2).inv) ≫ δ π.box p x
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  exact (π.μ_map_inv_δ x p).symm

end BraidedTensorCatProduct

end Canon

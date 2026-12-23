/-
Two constructions of the square-zero extension of a braided tensor category.
-/
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Basic
import Canon.Published3.TensorCat.SquareZeroExtension

/-!
# Two constructions of the square-zero extension of a braided tensor category

The pairs of objects of a braided tensor category form its square-zero extension.  They are
written in two ways, as elements of a product and of a separate structure.  The functor which
rewrites pairs is an equivalence of braided tensor categories and carries the inclusions in degree
zero and the augmentations to each other.

## Main definitions and results

* `Published3.Links.SquareZeroPairs.toPairs`: the functor.
* `Published3.Links.SquareZeroPairs.exists_equivalence`: it is an equivalence of braided tensor
  categories.
* `Published3.Links.SquareZeroPairs.nonempty_inclusion_iso`,
  `Published3.Links.SquareZeroPairs.nonempty_augmentation_iso`: the two braided functors agree.
-/

noncomputable section

namespace Published3.Links.SquareZeroPairs

open CategoryTheory Limits MonoidalCategory PrTensor
open BraidedDualizability.BrTensModel.Duals

universe v u

section Pairs

variable (C : Type u) [Category.{v} C]

/-- The functor which rewrites pairs. -/
def toPairs : SquareZero C ⥤ SquareZeroExtension C where
  obj x := (x.zero', x.one')
  map f := (f.zero', f.one')

instance : (toPairs C).Faithful where
  map_injective h := SquareZero.hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : (toPairs C).Full where
  map_surjective f := ⟨⟨f.1, f.2⟩, rfl⟩

instance : (toPairs C).EssSurj where
  mem_essImage y := ⟨⟨y.1, y.2⟩, ⟨Iso.refl _⟩⟩

instance : (toPairs C).IsEquivalence where

variable [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C]

instance : (toPairs C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun x y => Iso.refl ((toPairs C).obj x ⊗ (toPairs C).obj y)
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun _ _ _ => SquareZero.associator_id _ _ _
      left_unitality := fun _ => SquareZero.leftUnitor_id _
      right_unitality := fun _ => SquareZero.rightUnitor_id _ }

variable [BraidedCategory C]

instance : (toPairs C).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Pairs

variable {k : Type u} [Field k] (X : BrTensCat k)

attribute [local instance] Links.PresentableBiproducts.hasBinaryBiproducts
  Links.PresentableBiproducts.hasZeroObject Links.PresentableBiproducts.monoidalPreadditive

/-- The two square-zero extensions of a braided tensor category are equivalent as braided tensor
categories, by the functor which rewrites pairs. -/
theorem exists_equivalence :
    ∃ F : BraidedFunctor (sqz X).carrier (squareZeroExtension X).carrier,
      F.toFunctor = toPairs X.carrier ∧ F.toFunctor.IsEquivalence ∧
        Canon.IsCocontinuousLinear k F.toFunctor := by
  have h : (toPairs X.carrier).IsEquivalence := inferInstance
  exact ⟨(⟨toPairs X.carrier, inferInstance⟩ :
    BraidedFunctor (SquareZero X.carrier) (SquareZeroExtension X.carrier)), rfl, h, ⟨rfl⟩,
      ⟨fun _ _ => rfl⟩, inferInstanceAs (PreservesColimitsOfSize.{u, u} (toPairs X.carrier))⟩

/-- A monoidal natural isomorphism is an isomorphism of braided functors. -/
def isoMk {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
    [MonoidalCategory D] [BraidedCategory D] {F G : BraidedFunctor C D}
    (e : F.toFunctor ≅ G.toFunctor) [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := ⟨e.hom, inferInstance⟩
  inv := ⟨e.inv, inferInstance⟩
  hom_inv_id := BraidedFunctor.Hom.ext e.hom_inv_id
  inv_hom_id := BraidedFunctor.Hom.ext e.inv_hom_id

open ZeroObject in
/-- The functor which rewrites pairs carries the one inclusion in degree zero to the other. -/
theorem nonempty_inclusion_iso :
    Nonempty ((⟨sqzZero X ⋙ toPairs X.carrier, inferInstance⟩ :
      BraidedFunctor X.carrier (SquareZeroExtension X.carrier)) ≅
        squareZeroInclusion X.carrier) := by
  have h0 := isZero_zero X.carrier
  refine ⟨@isoMk _ _ _ _ _ _ _ _ _ _ (NatIso.ofComponents (fun a => Iso.refl (a, 0)) fun f => ?_)
    ⟨?_, fun a b => ?_⟩⟩
  · exact SquareZeroExtension.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (h0.eq_of_tgt _ _)
  · refine SquareZeroExtension.hom_ext ?_ (h0.eq_of_tgt _ _)
    change (𝟙 (𝟙_ X.carrier) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  · refine SquareZeroExtension.hom_ext ?_ (h0.eq_of_tgt _ _)
    change (𝟙 (a ⊗ b) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 a ⊗ₘ 𝟙 b) ≫ 𝟙 _
    simp

/-- The functor which rewrites pairs carries the one augmentation to the other. -/
theorem nonempty_augmentation_iso :
    Nonempty ((⟨sqzAug X, inferInstance⟩ : BraidedFunctor (SquareZero X.carrier) X.carrier) ≅
      ⟨toPairs X.carrier ⋙ (squareZeroAugmentation X.carrier).toFunctor, inferInstance⟩) := by
  refine ⟨@isoMk _ _ _ _ _ _ _ _ _ _ (NatIso.ofComponents (fun a => Iso.refl a.zero') fun f => ?_)
    ⟨?_, fun a b => ?_⟩⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change 𝟙 (𝟙_ X.carrier) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  · change 𝟙 (a.zero' ⊗ b.zero') ≫ 𝟙 _ = (𝟙 a.zero' ⊗ₘ 𝟙 b.zero') ≫ 𝟙 _ ≫ 𝟙 _
    simp

end Published3.Links.SquareZeroPairs

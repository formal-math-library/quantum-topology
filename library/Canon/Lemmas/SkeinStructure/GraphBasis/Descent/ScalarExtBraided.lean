/-
The braiding of an extension of scalars.
-/
import Canon.Lemmas.TensorCat.ScalarExt.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided extensions of scalars

The extension of scalars of a braided linear category is braided by the images of the braidings,
the embedding is a braided functor, and an automorphism of the identity extends.

## Main definitions

* `SkeinStructure.GraphBasis.scalarExtBraided`: the braiding.
* `SkeinStructure.GraphBasis.scalarExtEmbeddingBraided`: the embedding is braided.
* `SkeinStructure.GraphBasis.scalarExtTwist`: the extension of an automorphism of the identity.
-/

open CategoryTheory MonoidalCategory TensorCat.ScalarExt

universe w w' v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- An automorphism of the identity functor, extended to the extension of scalars. -/
def scalarExtTwist (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 (TensorCat.ScalarExt k L C) ≅ 𝟭 (TensorCat.ScalarExt k L C) :=
  NatIso.ofComponents (fun X => (embedding k L C).mapIso (θ.app X.obj)) fun {X Y} s => by
    induction s using hom_induction with
    | homMk a f =>
      change homMk a f ≫ homMk 1 _ = homMk 1 _ ≫ homMk a f
      rw [homMk_comp_homMk, homMk_comp_homMk, mul_one, one_mul]
      exact congrArg _ (θ.hom.naturality f)
    | add s t hs ht => simp_all

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The extension of scalars of a braided category is braided. -/
instance scalarExtBraided : BraidedCategory (TensorCat.ScalarExt k L C) where
  braiding X Y := (embedding k L C).mapIso (β_ X.obj Y.obj)
  braiding_naturality_right X {Y Z} s := by
    induction s using hom_induction with
    | homMk a f =>
      change X ◁ homMk a f ≫ homMk 1 _ = homMk 1 _ ≫ homMk a f ▷ X
      rw [whiskerLeft_homMk, homMk_whiskerRight, homMk_comp_homMk, homMk_comp_homMk, mul_one,
        one_mul]
      exact congrArg _ (BraidedCategory.braiding_naturality_right X.obj f)
    | add s t hs ht =>
      rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]
      rw [Preadditive.add_comp, Preadditive.comp_add, hs, ht]
  braiding_naturality_left {X Y} s Z := by
    induction s using hom_induction with
    | homMk a f =>
      change homMk a f ▷ Z ≫ homMk 1 _ = homMk 1 _ ≫ Z ◁ homMk a f
      rw [whiskerLeft_homMk, homMk_whiskerRight, homMk_comp_homMk, homMk_comp_homMk, mul_one,
        one_mul]
      exact congrArg _ (BraidedCategory.braiding_naturality_left f Z.obj)
    | add s t hs ht =>
      rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]
      rw [Preadditive.add_comp, Preadditive.comp_add, hs, ht]
  hexagon_forward X Y Z := by
    change homMk 1 _ ≫ homMk 1 _ ≫ homMk 1 _ =
      homMk 1 _ ▷ Z ≫ homMk 1 _ ≫ Y ◁ homMk 1 _
    simp only [whiskerLeft_homMk, homMk_whiskerRight, homMk_comp_homMk, mul_one]
    exact congrArg _ (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := by
    change homMk 1 _ ≫ homMk 1 _ ≫ homMk 1 _ =
      X ◁ homMk 1 _ ≫ homMk 1 _ ≫ homMk 1 _ ▷ Y
    simp only [whiskerLeft_homMk, homMk_whiskerRight, homMk_comp_homMk, mul_one]
    exact congrArg _ (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

/-- The embedding into the extension of scalars is monoidal. -/
instance scalarExtEmbeddingMonoidal : (embedding k L C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

/-- The embedding into the extension of scalars is braided. -/
instance scalarExtEmbeddingBraided : (embedding k L C).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end SkeinStructure.GraphBasis

end

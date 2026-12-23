import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors on decomposed objects and tensor products of objects

Let `X : I → C` be a family of objects of a preadditive category `C`, which need not have direct
sums, and let `D` be a preadditive category with finite direct sums.

* `Decomposition.mapBicone`, `Decomposition.mapIsoBiproduct`: an additive functor `G : C ⥤ D`
  sends an object with a decomposition into members of the family to the direct sum of the
  values of `G` on the summands.
* `Decomposition.nonempty_iso_tensor`: let the objects of `C` carry a product that is additive
  in each variable, in the sense that there are additive functors `L A` and `R B` of `C` with
  `(L A).obj B = (R B).obj A` for all objects `A` and `B`, and let `D` be monoidal with a tensor
  product that is additive in each variable.  If an additive functor `F : C ⥤ D` sends the
  product of any two members of the family to an object isomorphic to the tensor product of
  their images, then it does so for any two objects that have decompositions into members of the
  family.
-/

namespace CategoryTheory.Semisimple

open Limits MonoidalCategory

universe v u₁ u₂ u₃

variable {C : Type u₁} [Category.{v} C] [Preadditive C]
  {D : Type u₂} [Category.{v} D] [Preadditive D]
  {I : Type u₃} {X : I → C}

namespace Decomposition

variable {Z : C}

open Classical in
/-- The image of a decomposition under an additive functor: the bicone over the images of the
summands whose vertex is the image of the decomposed object, with the images of the inclusions
and of the projections. -/
def mapBicone (G : C ⥤ D) [G.Additive] (d : Decomposition X Z) :
    Bicone fun j : Fin d.n => G.obj (X (d.idx j)) where
  pt := G.obj Z
  π j := G.map (d.π j)
  ι j := G.map (d.ι j)
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, ← G.map_comp, d.ι_π, G.map_id]
      rfl
    · rw [dif_neg h, ← G.map_comp, d.ι_π_ne j j' h, G.map_zero]

/-- The image of a decomposition under an additive functor is a bilimit bicone. -/
def mapBiconeIsBilimit (G : C ⥤ D) [G.Additive] (d : Decomposition X Z) :
    (d.mapBicone G).IsBilimit :=
  isBilimitOfTotal _ <| by
    change ∑ j, G.map (d.π j) ≫ G.map (d.ι j) = 𝟙 (G.obj Z)
    simp only [← G.map_comp]
    rw [← G.map_sum, d.total, G.map_id]

/-- An additive functor to a category with finite direct sums sends a decomposed object to the
direct sum of its values on the summands. -/
noncomputable def mapIsoBiproduct [HasFiniteBiproducts D] (G : C ⥤ D) [G.Additive]
    (d : Decomposition X Z) : G.obj Z ≅ ⨁ fun j : Fin d.n => G.obj (X (d.idx j)) :=
  biproduct.uniqueUpToIso _ (d.mapBiconeIsBilimit G)

/-- **Products of decomposed objects.**  Let `L A` and `R B` be additive endofunctors of `C`,
for all objects `A` and `B`, with `(L A).obj B = (R B).obj A`: a product of objects that is
additive in each variable.  Let `F` be an additive functor from `C` to a monoidal category whose
tensor product is additive in each variable and which has finite direct sums.  If `F` sends the
product of any two members of the family `X` to an object isomorphic to the tensor product of
their images, then it sends the product of any two objects with decompositions into members of
`X` to an object isomorphic to the tensor product of their images. -/
theorem nonempty_iso_tensor [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] (L R : C → C ⥤ C) [∀ A, (L A).Additive] [∀ B, (R B).Additive]
    (hLR : ∀ A B, (L A).obj B = (R B).obj A)
    (h : ∀ i i', Nonempty (F.obj ((L (X i)).obj (X i')) ≅ F.obj (X i) ⊗ F.obj (X i')))
    {P P' : C} (d : Decomposition X P) (d' : Decomposition X P') :
    Nonempty (F.obj ((L P).obj P') ≅ F.obj P ⊗ F.obj P') := by
  -- the product of `P` and `P'` is the direct sum of the products of their summands
  let e₁ : F.obj ((L P).obj P') ≅
      ⨁ fun j : Fin d.n => F.obj ((L (X (d.idx j))).obj P') :=
    F.mapIso (eqToIso (hLR P P')) ≪≫ d.mapIsoBiproduct (R P' ⋙ F) ≪≫
      biproduct.mapIso fun j => F.mapIso (eqToIso (hLR (X (d.idx j)) P').symm)
  let e₂ : ∀ j : Fin d.n, F.obj ((L (X (d.idx j))).obj P') ≅
      ⨁ fun l : Fin d'.n => F.obj (X (d.idx j)) ⊗ F.obj (X (d'.idx l)) := fun j =>
    d'.mapIsoBiproduct (L (X (d.idx j)) ⋙ F) ≪≫
      biproduct.mapIso fun l => (h (d.idx j) (d'.idx l)).some
  -- the tensor product of the images is the same direct sum
  let e₃ : F.obj P ⊗ F.obj P' ≅
      ⨁ fun j : Fin d.n => F.obj (X (d.idx j)) ⊗ ⨁ fun l : Fin d'.n => F.obj (X (d'.idx l)) :=
    (d.mapIsoBiproduct F ⊗ᵢ d'.mapIsoBiproduct F) ≪≫ rightDistributor _ _
  let e₄ : ∀ j : Fin d.n,
      (F.obj (X (d.idx j)) ⊗ ⨁ fun l : Fin d'.n => F.obj (X (d'.idx l))) ≅
        ⨁ fun l : Fin d'.n => F.obj (X (d.idx j)) ⊗ F.obj (X (d'.idx l)) := fun j =>
    leftDistributor _ _
  exact ⟨e₁ ≪≫ biproduct.mapIso e₂ ≪≫ (biproduct.mapIso e₄).symm ≪≫ e₃.symm⟩

end Decomposition

end CategoryTheory.Semisimple

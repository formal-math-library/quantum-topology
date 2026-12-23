import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.ReverseBraided
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The monoidal product of tensor categories, the unit and the braiding reverse

The monoidal product of the Morita categories of tensor and of braided tensor categories is the
Deligne–Kelly product with the tensor structure, and the braiding, of pairs. It is recorded as a
structure on the product category; the unit is the category of vector spaces.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

/-- The data exhibiting the tensor category `P` as the product of `C` and `D`: a monoidal functor
on pairs which is a Deligne–Kelly product of the underlying categories.


-/
structure TensorCatProduct (C D P : TensorCat.{w, v, u} k) where
  /-- The functor on pairs. -/
  box : C.carrier × D.carrier ⥤ P.carrier
  [monoidal : box.Monoidal]
  /-- It is a Deligne–Kelly product. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj box)

instance TensorCatProduct.instMonoidalBox {C D P : TensorCat.{w, v, u} k}
    (X : TensorCatProduct C D P) : X.box.Monoidal :=
  X.monoidal

/-- The data exhibiting the braided tensor category `P` as the product of `A` and `B`: a product
of tensor categories in which the pair of braidings goes to the braiding.


-/
structure BraidedTensorCatProduct (A B P : BraidedTensorCat.{w, v, u} k) extends
    TensorCatProduct A.toTensorCat B.toTensorCat P.toTensorCat where
  /-- The pair of braidings goes to the braiding. -/
  map_braiding (x y : A.carrier × B.carrier) :
    μ box x y ≫ box.map (Prod.mkHom (β_ x.1 y.1).hom (β_ x.2 y.2).hom) =
      (β_ (box.obj x) (box.obj y)).hom ≫ μ box y x

namespace BraidedTensorCat

/-- The braiding reverse of a braided tensor category: the same tensor category with each
braiding replaced by the inverse of the one in the other order.

-/
abbrev rev (A : BraidedTensorCat.{w, v, u} k) : BraidedTensorCat.{w, v, u} k where
  toTensorCat := A.toTensorCat
  braided := reverseBraidedCategory A.carrier

variable (k) in
/-- The category of vector spaces, the unit of the monoidal product.


-/
noncomputable def vect : BraidedTensorCat.{w, w, w + 1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := (PresentableLinearCategory.module k).isLocallyPresentable
  preservesColimits_tensorLeft _ := inferInstance
  preservesColimits_tensorRight X :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end BraidedTensorCat

end Canon

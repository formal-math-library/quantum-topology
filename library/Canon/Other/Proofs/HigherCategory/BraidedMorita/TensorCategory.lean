import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Tensor categories, central algebras and centred bimodules in presentable linear categories

The data of the Morita 4-category of braided tensor categories in degrees 0, 1 and 2: braided
tensor categories, tensor categories with a central structure, and centred bimodule categories,
all of whose underlying categories are locally presentable and all of whose operations are
cocontinuous in each variable.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [CommRing k]

set_option linter.checkUnivs false in
/-- A tensor category: a presentable linear category with a bilinear monoidal structure whose
tensor product is cocontinuous in each variable.


-/
structure TensorCat extends PresentableLinearCategory.{w, v, u} k where
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  preservesColimits_tensorLeft (X : carrier) :
    PreservesColimitsOfSize.{v, v} (tensorLeft X)
  preservesColimits_tensorRight (X : carrier) :
    PreservesColimitsOfSize.{v, v} (tensorRight X)

namespace TensorCat

variable {k}

instance : CoeSort (TensorCat.{w, v, u} k) (Type u) := ⟨fun C ↦ C.carrier⟩

instance (C : TensorCat.{w, v, u} k) : MonoidalCategory C.carrier := C.monoidal

instance (C : TensorCat.{w, v, u} k) : MonoidalPreadditive C.carrier := C.monoidalPreadditive

instance (C : TensorCat.{w, v, u} k) : MonoidalLinear k C.carrier := C.monoidalLinear

end TensorCat

set_option linter.checkUnivs false in
/-- A braided tensor category: a tensor category with a braiding. These are the objects of the
Morita 4-category of braided tensor categories.

-/
structure BraidedTensorCat extends TensorCat.{w, v, u} k where
  [braided : BraidedCategory carrier]

namespace BraidedTensorCat

variable {k}

instance : CoeSort (BraidedTensorCat.{w, v, u} k) (Type u) := ⟨fun A ↦ A.carrier⟩

instance (A : BraidedTensorCat.{w, v, u} k) : BraidedCategory A.carrier := A.braided

end BraidedTensorCat

variable {k}

/-- A bimodule category between tensor categories: a presentable linear category with a left
action of `C` and a right action of `D` that commute, both cocontinuous in each variable. These
are the 1-morphisms from `C` to `D` of the Morita 3-category of tensor categories.

-/
structure TensorCatBimodule (C D : TensorCat.{w, v, u} k) extends
    PresentableLinearCategory.{w, v, u} k where
  [leftAction : MonoidalLeftAction C.carrier carrier]
  [rightAction : MonoidalRightAction D.carrier carrier]
  [bimodule : BimoduleCategory k C.carrier D.carrier carrier]
  preservesColimits_left (c : C.carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft carrier c)
  preservesColimits_left' (m : carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight C.carrier m)
  preservesColimits_right (d : D.carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight carrier d)
  preservesColimits_right' (m : carrier) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D.carrier m)

namespace TensorCatBimodule

variable {C D : TensorCat.{w, v, u} k}

instance : CoeSort (TensorCatBimodule C D) (Type u) := ⟨fun M ↦ M.carrier⟩

instance (M : TensorCatBimodule C D) : MonoidalLeftAction C.carrier M.carrier := M.leftAction

instance (M : TensorCatBimodule C D) : MonoidalRightAction D.carrier M.carrier := M.rightAction

instance (M : TensorCatBimodule C D) : BimoduleCategory k C.carrier D.carrier M.carrier :=
  M.bimodule

end TensorCatBimodule

/-- An `A`-`B`-central algebra: a tensor category with an `A`-`B`-central structure. These are
the 1-morphisms from `A` to `B` of the Morita 4-category of braided tensor categories.


-/
structure CentralAlgebra (A B : BraidedTensorCat.{w, v, u} k) extends TensorCat.{w, v, u} k where
  /-- The central structure. -/
  central : CentralStructure k A.carrier B.carrier carrier

namespace CentralAlgebra

variable {A B : BraidedTensorCat.{w, v, u} k}

instance : CoeSort (CentralAlgebra A B) (Type u) := ⟨fun C ↦ C.carrier⟩

end CentralAlgebra

/-- An `A`-`B`-centred `C`-`D`-bimodule category: a presentable linear bimodule category, with
both actions cocontinuous in each variable and with centred structures for `A` and for the reverse
of `B`. These are the 2-morphisms of the Morita 4-category of braided tensor categories.


-/
structure CenteredBimodule {A B : BraidedTensorCat.{w, v, u} k} (C D : CentralAlgebra A B)
    extends TensorCatBimodule C.toTensorCat D.toTensorCat where
  /-- The centred structure for `A`. -/
  centeredLeft : CenteredStructure k C.central.left D.central.left carrier
  /-- The centred structure for the reverse of `B`. -/
  centeredRight : CenteredStructure k C.central.right D.central.right carrier

namespace CenteredBimodule

variable {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

instance : CoeSort (CenteredBimodule C D) (Type u) := ⟨fun M ↦ M.carrier⟩

instance (M : CenteredBimodule C D) : MonoidalLeftAction C.carrier M.carrier := M.leftAction

instance (M : CenteredBimodule C D) : MonoidalRightAction D.carrier M.carrier := M.rightAction

instance (M : CenteredBimodule C D) : BimoduleCategory k C.carrier D.carrier M.carrier :=
  M.bimodule

/-- A functor of centred bimodules: a cocontinuous bimodule functor that is centred for `A` and
for the reverse of `B`. These are the 3-morphisms of the Morita 4-category of braided tensor
categories.

-/
structure Hom (M N : CenteredBimodule C D) where
  /-- The underlying bimodule functor. -/
  functor : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier
  preservesColimits : PreservesColimitsOfSize.{v, v} functor.toFunctor
  centered_left : functor.IsCentered M.centeredLeft N.centeredLeft
  centered_right : functor.IsCentered M.centeredRight N.centeredRight

end CenteredBimodule

end Canon

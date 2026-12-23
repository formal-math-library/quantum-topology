import Canon.Other.Proofs.Category.Semisimple
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Grothendieck group of a category of finite length

The free abelian group on the isomorphism classes of simple objects of a category, with its
distinguished basis. For a monoidal category with an exact tensor product it carries the ring
structure defined in `Canon.Category.Fusion.GrothendieckRing`.

## Main definitions

* `Canon.GrothendieckRing k C`, `Canon.GrothendieckRing.basis k C`
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

noncomputable section

namespace Canon

/-- The Grothendieck group of a `k`-linear category whose objects have finite length: the free
abelian group on the isomorphism classes of simple objects. It is the underlying group of the
Grothendieck ring; the class of an object is `GrothendieckRing.classOf`, and the product is a
separate structure, `GrothendieckRing.instRing`, which needs a tensor product.


-/
def GrothendieckRing (_k : Type w) (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Type u :=
  SimpleClass C →₀ ℤ

namespace GrothendieckRing

instance instAddCommGroup (k : Type w) (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    AddCommGroup (GrothendieckRing k C) :=
  inferInstanceAs (AddCommGroup (_ →₀ ℤ))

/-- The distinguished basis of the Grothendieck group, indexed by the classes of simple objects.

-/
def basis (k : Type w) (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    Module.Basis (SimpleClass C) ℤ (GrothendieckRing k C) :=
  .ofRepr (AddEquiv.refl _).toIntLinearEquiv

end GrothendieckRing

end Canon

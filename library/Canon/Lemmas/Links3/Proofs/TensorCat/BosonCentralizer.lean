import Canon.Other.Proofs.Lemmas.Category.ModularExtension.CondensationExistence
import Canon.TensorCat.Centralizer

/-!
# The centralizer of a boson

The proofs on the condensation of bosons use the tensor subcategory `Canon.BosonData.centralizing`
of a braided category.  Its objects are the official centralizer of the boson.

## Main results

* `Published3.Links.BosonCentralizer.centralizer_eq`: the two notions of a centralizer agree.
* `Published3.Links.BosonCentralizer.centralizing_eq`: the tensor subcategory of a boson.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.BosonCentralizer

/-- The centralizer of a class of objects of a braided category is the official one. -/
theorem centralizer_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (K : ObjectProperty C) : Canon.centralizer K = TensorCat.centralizer K :=
  rfl

variable {Q : Type u} [Category.{v} Q] [Abelian Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  [RigidCategory Q] [BraidedCategory Q]

/-- **The centralizer of a boson** consists of the objects of the official centralizer of the class
of the one object `b.obj`. -/
theorem centralizing_eq (b : Canon.BosonData Q) :
    b.centralizing.prop = TensorCat.centralizer (ObjectProperty.singleton b.obj) :=
  rfl

end Published3.Links.BosonCentralizer

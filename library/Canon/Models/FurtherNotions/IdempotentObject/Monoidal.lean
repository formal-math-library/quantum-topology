/-
The monoidal bicategory of objects with idempotents.
-/
import Canon.Models.FurtherNotions.IdempotentObject.Unit

/-!
# The monoidal bicategory of objects with idempotents

A monoidal structure on a bicategory `B` gives one on the objects of `B` with idempotents.  All of
its 2-morphisms are those of `B`, so its axioms are those of `B`.

## Main definitions

* `CategoryTheory.Bicategory.IdempotentObject.monoidalBicategory M`: the monoidal structure.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.IdempotentObject

variable {B : Type u} [Bicategory.{w, v} B]

/-- The pentagonator of objects with idempotents. -/
def pentagonator {S : TensorAssociator B} (π : Pentagonator S) :
    Pentagonator (tensorAssociator S) where
  app X Y Z W := isoMk (π.app X.obj Y.obj Z.obj W.obj)
  naturality f g h k := π.naturality f.1 g.1 h.1 k.1

/-- The 2-unitors of objects with idempotents. -/
def twoUnitors {S : TensorAssociator B} {U : TensorUnit S} (ν : TwoUnitors U) :
    TwoUnitors (tensorUnit U) where
  lambda X Y := isoMk (ν.lambda X.obj Y.obj)
  lambda_naturality f g := ν.lambda_naturality f.1 g.1
  mu X Y := isoMk (ν.mu X.obj Y.obj)
  mu_naturality f g := ν.mu_naturality f.1 g.1
  rho X Y := isoMk (ν.rho X.obj Y.obj)
  rho_naturality f g := ν.rho_naturality f.1 g.1

theorem unitPrism₂ {S : TensorAssociator B} {π : Pentagonator S} {U : TensorUnit S}
    {ν : TwoUnitors U} (h : ν.UnitPrism₂ π) :
    (twoUnitors ν).UnitPrism₂ (pentagonator π) := fun X Y Z => by
  exact h X.obj Y.obj Z.obj

theorem unitPrism₃ {S : TensorAssociator B} {π : Pentagonator S} {U : TensorUnit S}
    {ν : TwoUnitors U} (h : ν.UnitPrism₃ π) :
    (twoUnitors ν).UnitPrism₃ (pentagonator π) := fun X Y Z => by
  exact h X.obj Y.obj Z.obj

set_option maxHeartbeats 1000000 in
-- the two sides agree by unfolding, which is long
theorem associahedron {S : TensorAssociator B} {π : Pentagonator S} (h : π.Associahedron) :
    (pentagonator π).Associahedron := fun V W X Y Z => by
  exact h V.obj W.obj X.obj Y.obj Z.obj

/-- The monoidal structure on the objects with idempotents. -/
def monoidalBicategory (M : MonoidalBicategory B) : MonoidalBicategory (IdempotentObject B) where
  toTensorAssociator := tensorAssociator M.toTensorAssociator
  pentagonator := pentagonator M.pentagonator
  associahedron := associahedron M.associahedron
  tensorUnit := tensorUnit M.tensorUnit
  twoUnitors := twoUnitors M.twoUnitors
  unitPrism₂ := unitPrism₂ M.unitPrism₂
  unitPrism₃ := unitPrism₃ M.unitPrism₃

end CategoryTheory.Bicategory.IdempotentObject

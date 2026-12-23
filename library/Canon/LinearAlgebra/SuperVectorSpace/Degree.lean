import Canon.LinearAlgebra.SuperVectorSpace.Basic
import Canon.CategoryTheory.Monoidal.Braided.Reverse


noncomputable section

universe u

open CategoryTheory DirectSum

namespace CategoryTheory.SuperVect

variable {k : Type u} [Field k]

variable (X : SuperVect k) in
def homogeneousPart (i : ZMod 2) :
    Submodule k (⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j) :=
  LinearMap.range
    (DirectSum.lof k (ZMod 2) (fun j => (id X : ZMod 2 → ModuleCat.{u} k) j) i)

variable (X : SuperVect k) in
def IsHomogeneous (x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j) : Prop :=
  SetLike.IsHomogeneousElem (homogeneousPart X) x

def degree {X : SuperVect k}
    (x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j)
    (hx : IsHomogeneous X x) (_hx0 : x ≠ 0) : ZMod 2 :=
  Classical.choose hx

variable (X : SuperVect k) in
def superdim : Cardinal.{u} × Cardinal.{u} :=
  (Module.rank k ((X : GradedObject (ZMod 2) (ModuleCat.{u} k)) 0),
    Module.rank k ((X : GradedObject (ZMod 2) (ModuleCat.{u} k)) 1))

end CategoryTheory.SuperVect

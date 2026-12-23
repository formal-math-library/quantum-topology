import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint
import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Duals and full dualisability

A symmetric monoidal `(∞, n)`-category has duals when objects have duals in its homotopy category
and it has adjoints; an object is fully dualisable when it is hit, up to equivalence, from one
with duals. Both are read off from an injectively fibrant model.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

/-- The delooping admits adjoints for `1`-morphisms: for an injectively fibrant symmetric monoidal
complete `n`-fold Segal space, `n ≥ 1`, every object has a left and a right dual in the homotopy
category. -/
def HasStrictDualsForObjects (A : GammaSpace (n + 1)) : Prop :=
  HasAdjointsForOneMorphisms A.deloop

/-- A symmetric monoidal `(∞, n)`-category, `n ≥ 1`, has duals for objects: every object has a left
and a right dual in the homotopy category, that is, the delooping of an injectively fibrant diagram
levelwise weakly equivalent to it admits adjoints for `1`-morphisms.



-/
def HasDualsForObjects (A : GammaSpace (n + 1)) : Prop :=
  ∃ (A' : GammaSpace (n + 1)) (j : A ⟶ A'),
    IsLevelwiseWeakEquivalence j ∧ IsInjectivelyFibrant A' ∧ A'.HasStrictDualsForObjects

/-- An injectively fibrant symmetric monoidal complete `n`-fold Segal space which has duals: it
has duals for objects and it has adjoints; for `n = 0`, that its delooping, an `(∞, 1)`-category,
has adjoints. -/
def HasStrictDuals : ∀ {n : ℕ}, GammaSpace n → Prop
  | 0, A => HasAdjoints A.deloop
  | _ + 1, A => A.HasStrictDualsForObjects ∧ HasAdjoints (A.level 1)

/-- A symmetric monoidal `(∞, n)`-category has duals: an injectively fibrant diagram levelwise
weakly equivalent to it has duals for objects and has adjoints.



-/
def HasDuals (A : GammaSpace n) : Prop :=
  ∃ (A' : GammaSpace n) (j : A ⟶ A'),
    IsLevelwiseWeakEquivalence j ∧ IsInjectivelyFibrant A' ∧ A'.HasStrictDuals

/-- The objects of a diagram of multi-simplicial spaces over finite pointed sets: those of its
level at `⟨1⟩`, the vertices of the space at level `(⟨1⟩, [0], …, [0])`.

-/
abbrev Object (A : GammaSpace n) : Type _ := (A.level 1).Object

/-- The image of an object under a map of diagrams.

-/
def mapObject {A B : GammaSpace n} (F : A ⟶ B) (x : A.Object) : B.Object :=
  MultiSimplicialSpace.Object.map
    (CategoryTheory.Functor.whiskerLeft (Prod.sectR (SegalGamma.mk 1) (MultiSimplex n)ᵒᵖ) F) x

/-- An object of a symmetric monoidal `(∞, n)`-category is fully dualisable when it lies in the
essential image of a symmetric monoidal functor out of a symmetric monoidal `(∞, n)`-category with
duals.



-/
def IsFullyDualizable (A : GammaSpace n) (x : A.Object) : Prop :=
  A.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧
  ∃ (A' : GammaSpace n) (j : A ⟶ A') (D : GammaSpace n) (F : D ⟶ A') (y : D.Object),
    IsLevelwiseWeakEquivalence j ∧ IsInjectivelyFibrant A' ∧
    D.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ D.HasDuals ∧
    SSet.π₀.mk (mapObject F y) = SSet.π₀.mk (mapObject j x)

end GammaSpace

end Canon

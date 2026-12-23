import Canon.Lemmas.Supergeometry.InternalTwist.Iso
import Canon.Lemmas.Supergeometry.InternalTwist.OfTwist
import Mathlib.CategoryTheory.Equivalence

/-!
# Twists are functors of internal categories

A twist over a manifold is the same as a functor of internal categories, symmetric monoidal and in
families, from the super Euclidean bordism category over the manifold to the category `TA` of
topological algebras and their bimodules.

## Main results

* `Supermanifold.LineTwist.isEquivalence_internalFunctor`: the equivalence of the two notions.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The twists over `X` with their isomorphisms. -/
instance : Category (LineTwist I X) where
  Hom T T' := T.Iso T'
  id T := .refl T
  comp θ θ' := .trans θ θ'

/-- The functors from the bordism category over `X` to `TA` with their isomorphisms. -/
instance : Category (InternalFunctor I X) where
  Hom T T' := T.Iso T'
  id T := .refl T
  comp θ θ' := .trans θ θ'

/-- The twists of the functors from the bordism category over `X` to `TA`. -/
def InternalFunctor.twist : InternalFunctor I X ⥤ LineTwist I X where
  obj T := T.toTwist
  map θ := Iso.toTwist θ

/-- **Twists are functors of internal categories** from the super Euclidean bordism category over
`X` to the category `TA` of topological algebras and their bimodules.  These functors are the
quadruples `(T₀, T₁, μ, ε)` of a functor `T₀` from the objects over `X` to families of algebras
`AlgebraSheaf`, a functor `T₁` from the bordisms over `X` to families of bimodules `BimoduleSheaf`,
a natural isomorphism `μ` from the tensor product of the bimodules of two bordisms, over the algebra
of the object in the middle, to the bimodule of the glued bordism, and a natural isomorphism `ε`
from the algebra of an object to the bimodule of its identity.  Families of algebras and bimodules
are monoids and bimodules among the families of complete topological vector spaces, with the
completed projective tensor product.  The twist of the functor consists of the families `T₁`. -/
theorem LineTwist.isEquivalence_internalFunctor :
    (InternalFunctor.twist : InternalFunctor I X ⥤ LineTwist I X).IsEquivalence where
  faithful := ⟨fun h => (InternalFunctor.isoEquiv _ _).injective h⟩
  full := ⟨fun θ => (InternalFunctor.isoEquiv _ _).surjective θ⟩
  essSurj := ⟨fun T => ⟨T.toFunctor, ⟨CategoryTheory.Iso.refl T⟩⟩⟩

end Supermanifold

end

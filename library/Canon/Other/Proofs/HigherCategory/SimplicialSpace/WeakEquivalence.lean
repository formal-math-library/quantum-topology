import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Weak homotopy equivalences of simplicial sets

A morphism of simplicial sets is a weak equivalence when composition with it gives a bijection
between homotopy classes of maps into every Kan complex. For a Kan complex `Z`, the homotopy
classes of maps `X ⟶ Z` are the connected components of the internal hom `X ⟶[SSet] Z`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

universe u

namespace Canon

/-- A weak equivalence of simplicial sets: for every Kan complex `Z`, precomposition induces a
bijection from the connected components of the simplicial set of maps `Y ⟶ Z` to those of the
simplicial set of maps `X ⟶ Z`. These are the weak equivalences of the usual (Kan–Quillen)
model structure.


-/
def IsWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ Z : SSet.{u}, SSet.KanComplex Z →
    Function.Bijective (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z))

/-- A morphism of diagrams of simplicial sets which is a weak equivalence at each index.

-/
def IsLevelwiseWeakEquivalence {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{u}}
    (f : X ⟶ Y) : Prop :=
  ∀ j, IsWeakEquivalence (f.app j)

end Canon

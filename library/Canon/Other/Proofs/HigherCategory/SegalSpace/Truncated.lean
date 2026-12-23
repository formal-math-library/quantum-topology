import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# n-categories among `(∞, n)`-categories

An `(∞, n)`-category is an `n`-category when its spaces of `n`-morphisms between given parallel
`(n - 1)`-morphisms are homotopy equivalent to sets. The homotopy `n`-category of a space is the
universal map from it to an `n`-category, here also for `k`-tuply monoidal ones.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- A space is homotopy discrete, a `0`-type, when it is weakly equivalent to a set.

-/
def IsHomotopyDiscrete (S : SSet.{0}) : Prop :=
  ∃ (T : Type) (f : S ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T), IsWeakEquivalence f

namespace MultiSimplicialSpace

/-- The truncation condition: for `n = 0` the space is homotopy discrete, and otherwise the spaces
of morphisms between any two objects satisfy the condition one dimension down. -/
def IsTopTruncated : ∀ {n : ℕ}, MultiSimplicialSpace n → Prop
  | 0, X => IsHomotopyDiscrete (X.obj (op (MultiSimplex.zero 0)))
  | _ + 1, X => ∀ x y : X.Object, IsTopTruncated (Hom x y)

variable {k n : ℕ}

/-- A `k`-tuply monoidal `n`-category, and for `k = 0` an `n`-category: an injectively fibrant
`k`-tuply monoidal `(∞, n)`-category in which, after taking morphisms between objects `k + n`
times, every space is homotopy discrete. So its `n`-morphisms between parallel `(n - 1)`-morphisms
form sets.



-/
structure IsKTuplyMonoidalNCategory (X : MultiSimplicialSpace (k + n)) : Prop where
  /-- The space is a `k`-tuply monoidal `(∞, n)`-category. -/
  isKTuplyMonoidal : IsKTuplyMonoidal X
  /-- The space is injectively fibrant. -/
  isFibrant : IsInjectivelyFibrant X
  /-- The top morphisms form sets. -/
  isTopTruncated : IsTopTruncated X

/-- A map `η : X ⟶ T` makes `T` the homotopy `k`-tuply monoidal `n`-category of `X`: `T` is a
`k`-tuply monoidal `n`-category and restriction along `η` is an equivalence of mapping spaces into
every other one.


-/
structure IsHomotopyNCategory {X T : MultiSimplicialSpace (k + n)} (η : X ⟶ T) : Prop where
  /-- The target is a `k`-tuply monoidal `n`-category. -/
  isNCategory : IsKTuplyMonoidalNCategory T
  /-- The map is universal. -/
  universal : ∀ Z : MultiSimplicialSpace (k + n), IsKTuplyMonoidalNCategory Z →
    IsWeakEquivalence (mapSpace.precomp η Z)

end MultiSimplicialSpace

end Canon

import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.PrincipalGraph.IndexBelowFive
import Mathlib.Analysis.Complex.Basic

/-!
# The multiplication table of the eight even objects of the extended Haagerup subfactor

The vertices at even distance from the base of the first extended Haagerup graph carry eight
objects of a Frobenius class. Their products with the generator on the right are given by the
paths of length two of that graph, and those on the left by the same paths after exchanging the
two ends of the short arms.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.evenTable`: the paths of length two.
* `SmallIndexSubfactors.ExtendedHaagerup.IsEvenObjects`: eight objects with these products.
-/

open CategoryTheory Limits MonoidalCategory Module

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The even vertices of the first extended Haagerup graph: the long arm, the arm ending at `10`
and the arm ending at `13`. -/
def evenVertex : Fin 8 → Fin 14 :=
  ![0, 2, 4, 6, 8, 10, 11, 13]

/-- The numbers of paths of length two between the even vertices. -/
def evenTable (a b : Fin 8) : ℕ :=
  ∑ x, PointedGraph.extendedHaagerup.adj (evenVertex a) x *
    PointedGraph.extendedHaagerup.adj (evenVertex b) x

/-- The exchange of the ends `10` and `13` of the two short arms. -/
def swap : Fin 8 → Fin 8 :=
  ![0, 1, 2, 3, 4, 7, 6, 5]

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

/-- Eight orthonormal members, one for each even vertex of the first extended Haagerup graph,
with their products with the generator on the two sides. -/
structure IsEvenObjects (K : ObjectProperty C) (G : C) (T : Fin 8 → C) : Prop where
  /-- They are members. -/
  prop : ∀ a, K (T a)
  /-- They are orthonormal. -/
  orth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0
  /-- The first is the unit. -/
  unit : Nonempty (T 0 ≅ 𝟙_ C)
  /-- The products with the generator on the right. -/
  right : ∀ a, K.HasMultiplicity ℂ T (evenTable a) (T a ⊗ G)
  /-- The products with the generator on the left. -/
  left : ∀ a b, finrank ℂ (G ⊗ T a ⟶ T b) = evenTable (swap a) (swap b)

end ExtendedHaagerup

end SmallIndexSubfactors

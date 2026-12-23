import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.PrincipalGraph.IndexBelowFive
import Mathlib.Analysis.Complex.Basic

/-!
# The multiplication table of the four even objects of a subfactor with graph 2221

The vertices at even distance from the base of 2221 carry four objects of a Frobenius class: the
unit, the object of the centre and the two objects at the ends of the other long arms. Their
products with the generator on either side are given by the paths of length two of the graph.

## Main definitions

* `SmallIndexSubfactors.Izumi2221.evenPathTable`: the paths of length two.
* `SmallIndexSubfactors.Izumi2221.IsEvenObjects`: four objects with these products.
-/

open CategoryTheory Limits MonoidalCategory Module

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The even vertices of 2221: the base, the centre and the ends of the other long arms. -/
def evenVertex : Fin 4 → Fin 8 :=
  ![0, 2, 4, 6]

/-- The numbers of paths of length two between the even vertices. -/
def evenPathTable (a b : Fin 4) : ℕ :=
  ∑ x, PointedGraph.izumi2221.adj (evenVertex a) x * PointedGraph.izumi2221.adj (evenVertex b) x

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

/-- Four orthonormal members, one for each even vertex of 2221, with their products with the
generator on the two sides. -/
structure IsEvenObjects (K : ObjectProperty C) (G : C) (T : Fin 4 → C) : Prop where
  /-- They are members. -/
  prop : ∀ a, K (T a)
  /-- They are orthonormal. -/
  orth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0
  /-- The first is the unit. -/
  unit : Nonempty (T 0 ≅ 𝟙_ C)
  /-- The products with the generator on the right. -/
  right : ∀ a, K.HasMultiplicity ℂ T (evenPathTable a) (T a ⊗ G)
  /-- The products with the generator on the left. -/
  left : ∀ a b, finrank ℂ (G ⊗ T a ⟶ T b) = evenPathTable a b

end Izumi2221

end SmallIndexSubfactors

import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.Bordism.StructuredComparison
import Canon.Other.Proofs.HigherCategory.CobordismHypothesis
import Canon.Other.Proofs.HigherCategory.CobordismHypothesis.Structured
import Canon.Other.Proofs.HigherCategory.SegalSpace.FibrantSymmetricMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Homotopy fixed points among fully dualisable objects

The orthogonal group acts on framed field theories by change of framing, so that by the cobordism
hypothesis it acts on the fully dualisable objects of a symmetric monoidal `(∞, n)`-category. A
homotopy fixed point for a group mapping to it is an equivariant map out of a universal space of
the group; it is a structure on an object with a homotopy of its values at the point to that
object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hχ : Continuous χ)
  (E : Type) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- The equivariant maps from a space with an action to the space of framed theories with values
in a diagram, the group acting through changes of framing. -/
noncomputable abbrev equivariantTheories (C : GammaSpace n) : SSet.{0} :=
  SingularAction.equivariantMaps (SingularAction.ofMulAction (G := G) E)
    (((PBordFr.orthogonalAction n).comp χ hχ).onMapSpace C)

/-- An equivariant family as a map from the space to the space of framed theories. -/
noncomputable def equivariantTheories.family {C : GammaSpace n}
    (φ : (equivariantTheories χ hχ E C) _⦋0⦌) :
    TopCat.toSSet.obj (TopCat.of E) ⟶ mapSpace (PBordFr n) C :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ φ.1

/-- The values at the positively framed point of an equivariant family of theories, as a map from
the space with the action to the space of objects. -/
noncomputable def equivariantTheories.values {C : GammaSpace n}
    (φ : (equivariantTheories χ hχ E C) _⦋0⦌) :
    TopCat.toSSet.obj (TopCat.of E) ⟶ C.objectSpace :=
  equivariantTheories.family χ hχ E φ ≫
    GammaSpace.evalObject (PBordFr n) C (PBordFr.point n)

/-- The space of homotopy fixed points of a group `G` mapping to `O(n)` by `χ`, on the fully
dualisable objects of a symmetric monoidal `(∞, n)`-category `C`, given by an injectively fibrant
diagram: these objects form the space of framed field theories, on which `G` acts by changing
framings, and a fixed point is an equivariant map into it from a universal space `E` of `G`.


-/
noncomputable abbrev framedTheoryFixedPoints (_hE : IsUniversalSpace G E)
    (C : SymmetricMonoidalInfinityNCategory.{0} n) (_hC : IsInjectivelyFibrant C.space) :
    SSet.{0} :=
  equivariantTheories χ hχ E C.space

/-- The structure of a homotopy fixed point on an object `x`: a homotopy fixed point, that is an
equivariant map `φ` from the universal space `E` to the fully dualisable objects, and a homotopy
from the map that it gives to objects, the values of its theories at the positively framed point,
to the constant map at `x`.


-/
structure HomotopyFixedPointStructure (hE : IsUniversalSpace G E)
    (C : SymmetricMonoidalInfinityNCategory.{0} n) (hC : IsInjectivelyFibrant C.space)
    (x : C.space.Object) where
  /-- The homotopy fixed point. -/
  point : (framedTheoryFixedPoints χ hχ E hE C hC) _⦋0⦌
  /-- The homotopy from its values to the constant map at `x`. -/
  homotopy : SSet.Homotopy (equivariantTheories.values χ hχ E point) (SSet.const x)

end Canon

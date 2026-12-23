import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Grading
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RaiseMap

/-!
# The complex of the cohomology of the webs of a word

The terms are the cohomology of the webs for all levels of the letters of a coloured braid word. The
differential is made of the maps of the letters, which are inverse and direct images for the
correspondences between neighbouring levels.

## Main definitions

* `WebsterWilliamson.LevelWebs.letterMap`: the map of one letter.
* `WebsterWilliamson.LevelWebs.homology`: the homology of the complex.
-/

noncomputable section

universe w

namespace WebsterWilliamson.LevelWebs

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (Z : LevelWebs μ w)

instance (I : Levels μ w) : Finite (Z.web I).Vertex := Z.finite_vertex I

instance (I : Levels μ w) : Finite (Z.web I).Edge := Z.finite_edge I

variable {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R} (D : T.PivotImage)

/-- The map of one letter between the cohomology of the webs of neighbouring levels. -/
abbrev letterMap (t : Fin w.length) (I J : Levels μ w) :
    T.H ((Z.web I).stack k) →ₗ[R] T.H ((Z.web J).stack k) :=
  WebsterWilliamson.letterMap (fun h ↦ (Z.move h).lower T) (fun h ↦ (Z.move h).raise D) t I J

/-- The homology of the complex of the cohomology of the webs, in the internal degree `p` and the
homological degree `b`. -/
abbrev homology (G : T.Grading) (p b : ℤ) : Type w :=
  levelHomology (Z.letterMap D) (fun I ↦ G.piece ((Z.web I).stack k)) p b

end WebsterWilliamson.LevelWebs

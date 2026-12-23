import Canon.ClassicalLanglands.GrassmannianScheme
import Canon.Lemmas.SatakeTheory.GrassmannianNotions.Charts

/-!
# The dimension of the Grassmannian

The Grassmannian of `d`-dimensional subspaces of an `n`-dimensional coordinate space is smooth of
relative dimension `d (n - d)`, over any commutative ring, and over a field it has this dimension.

## Main results

* `SatakeTheory.smoothOfRelativeDimension_grassmannianScheme`
* `SatakeTheory.topologicalKrullDim_grassmannianScheme`
-/

open CategoryTheory AlgebraicGeometry Grassmannian

universe u

namespace SatakeTheory

/-- The Grassmannian of `d`-dimensional subspaces of an `n`-dimensional space is smooth of relative
dimension `d (n - d)`. -/
theorem smoothOfRelativeDimension_grassmannianScheme (k : Type u) [CommRing k] (ι : Type u) (d : ℕ)
    [Fintype ι] :
    SmoothOfRelativeDimension (d * (Fintype.card ι - d)) (grassmannianScheme k ι d).hom :=
  smoothOfRelativeDimension_toBase k ι d

/-- Over a field the Grassmannian of `d`-dimensional subspaces of an `n`-dimensional space has
dimension `d (n - d)`. -/
theorem topologicalKrullDim_grassmannianScheme (ι : Type u) (d : ℕ) (K : Type u) [Field K]
    [Fintype ι] (h : d ≤ Fintype.card ι) :
    topologicalKrullDim (grassmannianScheme K ι d).left = (d * (Fintype.card ι - d) : ℕ) :=
  topologicalKrullDim_scheme ι d K h

end SatakeTheory

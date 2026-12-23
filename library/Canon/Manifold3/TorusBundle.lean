/-
Torus bundles over the circle with monodromy in the modular group.
-/
import Canon.Manifold3.MappingTorus
import Canon.Surface.Torus
import Canon.Lemmas.Torus.Automorphism
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Torus bundles over the circle

A matrix `A` in `SL(2, ℤ)` acts on the torus `T² = ℝ² / ℤ²` by a linear automorphism. The torus
bundle `M_A` is the cylinder `T² × [0, 1]` with its ends glued by `(x, 1) ∼ (A x, 0)`, oriented
as a product, the torus first. In the language of mapping tori, where `(x, 0)` is glued to
`(f x, 1)`, it is the mapping torus of the automorphism of `A⁻¹`.

The torus is `Circle × Circle`, the class of `(s, t)` being `(exp (2πis), exp (2πit))`.

## Main definitions

* `Manifold3.torusAutomorphism A`: the diffeomorphism of the torus given by `A`.
* `Manifold3.TorusBundle A`: the torus bundle `M_A` as a topological space.
* `Manifold3.IsTorusBundleMap A o q`: the map `q : T² × ℝ → M` exhibits the oriented manifold
  `(M, o)` as `M_A`.
* `Manifold3.IsTorusBundle A o`: the oriented manifold `(M, o)` is `M_A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The automorphism of the torus `Circle × Circle = ℝ² / ℤ²` induced by the linear map of the
plane with the matrix `A` acting on column vectors.

See more: funar-torus-bundles-not p.2
Convention: the class of `(s, t)` is `(exp (2πis), exp (2πit))`, and `A` acts on column vectors. -/
def torusAutomorphism (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
  Torus.linDiffeomorph (a := A 0 0) (b := A 0 1) (c := A 1 0) (d := A 1 1)
    ((Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A.det_coe)

/-- The **torus bundle** `M_A` over the circle with monodromy `A ∈ SL(2, ℤ)`, as a topological
space: the quotient of `T² × ℝ` in which `(x, t + 1)` is identified with `(A x, t)`, that is,
`T² × [0, 1]` with `(x, 1)` glued to `(A x, 0)`. It is the mapping torus, in the sense of
`MappingTorusB`, of the automorphism of `A⁻¹`.

See more: funar-torus-bundles-not p.2
See more: funar-torus-bundles-not p.4
Convention: the gluing is `(x, 1) ∼ (A x, 0)`; the opposite gluing gives `M_(A⁻¹)`, a homeomorphic space; the topology is the quotient topology of `T² × ℝ`, given by the instance declared with it. -/
def TorusBundle (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type :=
  MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph

/-- The quotient topology of the torus bundle. -/
instance (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : TopologicalSpace (TorusBundle A) :=
  MappingTorusB.instTopologicalSpace _

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `q : T² × ℝ → M` exhibits the oriented manifold `(M, o)` as the torus bundle `M_A`:
it is the quotient map that identifies exactly the points related by `(x, t + 1) ∼ (A x, t)`, it
is a smooth local diffeomorphism, and it carries the product of the standard orientations of the
torus and of the line, the torus first, to `o`. -/
def IsTorusBundleMap (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (o : Manifold.Orientation I M)
    (q : (Circle × Circle) × ℝ → M) : Prop :=
  IsMappingTorusMap Surface.torusOrientation (torusAutomorphism A⁻¹) o q

/-- The oriented manifold `(M, o)` is the **torus bundle** `M_A` over the circle with monodromy
`A ∈ SL(2, ℤ)`, oriented by the product orientation of `T² × [0, 1]`: some map `T² × ℝ → M`
exhibits it as such.

See more: funar-torus-bundles-not p.2
See more: funar-torus-bundles-not p.4
Convention: `(x, 1)` is glued to `(A x, 0)`; the orientation is that of the product, torus first. The opposite gluing gives `M_(A⁻¹)`, which is `M_A` with the opposite orientation. -/
def IsTorusBundle (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (o : Manifold.Orientation I M) : Prop :=
  ∃ q : (Circle × Circle) × ℝ → M, IsTorusBundleMap A o q

end Manifold3

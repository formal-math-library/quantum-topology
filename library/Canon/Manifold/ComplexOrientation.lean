/-
The orientation of a complex manifold given by its complex structure.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complex orientation

A complex vector space with basis `e₁, …, e_m` is oriented as a real vector space by the basis
`e₁, i e₁, e₂, i e₂, …, e_m, i e_m`, independently of the complex basis.

## Main definitions

* `Manifold.IsComplexOrientation m o`: the orientation `o` of a complex manifold modelled on
  `ℂ^m` is the one of its complex structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The real basis `e₁, i e₁, …, e_m, i e_m` of `ℂ^m`. -/
def complexRealBasis (m : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin m)))) ℝ
      (EuclideanSpace ℂ (Fin m)) :=
  (Complex.basisOneI.smulTower (EuclideanSpace.basisFun (Fin m) ℂ).toBasis).reindex <|
    ((Equiv.prodComm (Fin 2) (Fin m)).trans finProdFinEquiv).trans <| finCongr (by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin, mul_comm])

/-- The orientation `o` of the complex manifold `X` modelled on `ℂ^m` is the orientation of its
complex structure: at every point it is that of the basis `e₁, i e₁, …, e_m, i e_m` of the
tangent space in the chart at the point.

See more: standard textbooks
Convention: the order of the real basis is `x₁, y₁, …, x_m, y_m`, so that the form `(i/2)^m dz₁ dz̄₁ ⋯ dz_m dz̄_m` is positive. -/
def IsComplexOrientation (m : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) X) : Prop :=
  ∀ x : X, o.toFun x = (complexRealBasis m).orientation

end Manifold

end

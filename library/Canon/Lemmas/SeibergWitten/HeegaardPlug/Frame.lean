/-
Frames of a three-manifold with given lengths.
-/
import Canon.Manifold.DifferentialForm
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Frames with given lengths

A frame of a three-manifold is a metric in which it is orthonormal. Two frames with the same metric
differ by a rotation or a reflection. If a two-form and a one-form are given whose product is
positive, there are metrics for which the two-form is the area of the planes orthogonal to a unit
vector, and the one-form is the scalar product with this vector.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsPositiveFrame`: smooth positive frames.
* `SeibergWitten.HeegaardPlug.HasSameLengths`: two frames have the same metric.
* `SeibergWitten.HeegaardPlug.IsUnitAt`: metrics that fit to a two-form and a one-form.
-/

open Manifold Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The vector fields `e` are a smooth positive frame of the oriented three-manifold. -/
structure IsPositiveFrame (o : Manifold.Orientation (𝓡 3) M)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop where
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ
  orientation (x : M) : ((isFrame.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

/-- At the point `x` the frames `e` and `f` give the same lengths. -/
def HasSameLengths (e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) : Prop :=
  ∀ a b : Fin 3 → ℝ, ∑ k, a k • e k x = ∑ k, b k • f k x → a ⬝ᵥ a = b ⬝ᵥ b

/-- At the point `x` the frame `e` gives length one to the vector whose scalar product is `η`, and
`dα` is the area of the plane orthogonal to it. -/
structure IsUnitAt (α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) : Prop where
  extDeriv_apply (a b : Fin 3 → ℝ) : extDeriv (𝓡 3) α x
    ![∑ k, a k • e k x, ∑ k, b k • e k x] = (fun k => η x fun _ => e k x) ⬝ᵥ (a ⨯₃ b)
  dotProduct_self : ((fun k => η x fun _ => e k x) ⬝ᵥ fun k => η x fun _ => e k x) = 1

end SeibergWitten.HeegaardPlug

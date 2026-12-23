import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The localised skein module of a knot exterior

The skein module `S` of the complement of a knot, with scalars `ℂ[t^±1]`, is a module over
`ℂ[t^±1][x]`, where `x` adds a meridian on the boundary torus. Sending `x` to `-(M + M⁻¹)` and
extending scalars to the localisation of `ℂ[t^±1, M^±1]` at the prime ideal of `1 + t` gives the
localised skein module.

## Main definitions

* `Port.LocalizedMeridianRing`
* `Port.Knot.IsMeridianExtension`
* `Port.Knot.LocalizedSkeinModule`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open LaurentPolynomial

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

namespace Port

/-- A smooth open embedding of `S¹ × ℂ` in the sphere, with injective differential, that carries
`S¹ × {0}` onto the knot. Its restriction to `S¹ × D²` is a closed tube about the knot. -/
def Knot.IsSmoothTube (K : Knot) (f : Circle × ℂ → SphereThree) : Prop :=
  Topology.IsOpenEmbedding f ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
    (∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
    Set.range (fun z => f (z, 0)) = K.1.sphereImage

end Port

end

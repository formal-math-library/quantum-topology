import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Smooth surgery on a knot in the three-sphere with a rational coefficient

The surgered manifold is given by an open gluing: the complement of the knot and a new open solid
torus, glued along their punctured tubes by the linear change of coordinates that takes the
meridian of the new solid torus to `p μ + q λ`. Unlike `IsRationalSurgery` the tube and the
gluing are smooth, so the manifold's smooth structure is that of the surgery.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The maps `τ`, `σ` and `ψ` exhibit the oriented manifold `N` as the result of surgery with
coefficient `p / q` on the knot `K` in the three-sphere: `τ` is a Seifert-framed tube of `K`, `ψ`
carries the complement of `K` diffeomorphically and preserving orientation onto the complement of
the core of the open solid torus `σ`, and the punctured tubes are glued by a matrix of
determinant one, so that the meridian `u ↦ σ (1, u)` runs along `p μ + q λ`.

-/
structure IsRationalSurgeryGluing (o : ManifoldOrientation (𝓡 3) N) (K : Set SphereThree)
    (p q : ℤ) (τ : Circle × ℂ → SphereThree) (σ : Circle × ℂ → N) (ψ : SphereThree → N) :
    Prop where
  tube : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K τ
  newTube_isOpenEmbedding : IsOpenEmbedding σ
  newTube_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ Kᶜ
  injOn : Set.InjOn ψ Kᶜ
  image_compl : ψ '' Kᶜ = (Set.range fun z : Circle => σ (z, 0))ᶜ
  orientation : ∀ x ∉ K, PreservesOrientation (differential (𝓡 3) (𝓡 3) ψ x).toLinearMap
    ((ManifoldOrientation.sphere 3).orient x) (o.orient (ψ x))
  gluing : ∃ e f : ℤ, e * p - q * f = 1 ∧ ∀ (z u : Circle) (r : ℝ), 0 < r →
    σ (z, (r : ℂ) * u) = ψ (τ (z ^ e * u ^ q, (r : ℂ) * (z ^ f * u ^ p : Circle)))

/-- The oriented manifold `N` is the result of smooth surgery with coefficient `p / q` on the
knot `K` in the three-sphere: some maps exhibit it as such.

-/
def IsSmoothRationalSurgery (o : ManifoldOrientation (𝓡 3) N) (K : Set SphereThree) (p q : ℤ) :
    Prop :=
  ∃ τ σ ψ, IsRationalSurgeryGluing o K p q τ σ ψ

end Canon

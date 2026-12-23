import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Surgery between closed oriented three-manifolds

Surgery along tubes in any closed oriented three-manifold, as a relation between manifolds. The
tubes of the result are obtained by exchanging the circle factors, so the relation is symmetric.
The classical proof that every manifold is surgery on the sphere compares manifolds by it and by
homeomorphisms which are diffeomorphisms away from finitely many points.

## Main definitions

* `IsTubeSystem τ`: disjoint open tubes in a manifold;
* `IsSurgeryExchange o o' τ σ ψ`: `ψ` exhibits surgery along `τ`, with new tubes `σ`;
* `IsSurgeryEquivalent M N`: some surgery on `M` gives `N`;
* `IsHomeomorphicOffPoints M N`: a homeomorphism that is a local diffeomorphism off a finite set;
* `HasSurgeryPresentation M`, `IsSurgeryGood M`: `M`, respectively every surgery on `M`, is, up to
  finitely many points, surgery on the sphere.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}

/-- Disjoint open tubes in a three-manifold, parametrised through their universal covers. -/
structure IsTubeSystem (τ : Fin n → ℝ × ℂ → M) : Prop where
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ i)
  periodic : ∀ i t z, τ i (t + 1, z) = τ i (t, z)
  eq_imp : ∀ i j p q, τ i p = τ j q → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k

/-- The union of the cores of tubes. -/
def tubeCores (τ : Fin n → ℝ × ℂ → M) : Set M := ⋃ i, range fun t => τ i (t, 0)

/-- `ψ` identifies the complements of the cores of `τ` and of `σ`, preserving orientation and
exchanging the circle factors of the punctured tubes. -/
structure IsSurgeryExchange (o : ManifoldOrientation (𝓡 3) M) (o' : ManifoldOrientation (𝓡 3) N)
    (τ : Fin n → ℝ × ℂ → M) (σ : Fin n → ℝ × ℂ → N) (ψ : M → N) : Prop where
  source_tubes : IsTubeSystem τ
  target_tubes : IsTubeSystem σ
  isLocalDiffeomorphAt : ∀ x ∉ tubeCores τ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x
  injOn : InjOn ψ (tubeCores τ)ᶜ
  image_compl : ψ '' (tubeCores τ)ᶜ = (tubeCores σ)ᶜ
  preservesOrientation : ∀ x ∉ tubeCores τ,
    PreservesOrientation (differential (𝓡 3) (𝓡 3) ψ x).toLinearMap (o.orient x) (o'.orient (ψ x))
  exchange : ∀ i t u, ∀ r : ℝ, 0 < r →
    σ i (t, r * unitPoint u) = ψ (τ i (u, r * unitPoint t))

/-- Some surgery along tubes in `M` gives `N`. -/
def IsSurgeryEquivalent (M N : ClosedOrientedManifold 3) : Prop :=
  ∃ (n : ℕ) (τ : Fin n → ℝ × ℂ → M.carrier) (σ : Fin n → ℝ × ℂ → N.carrier)
    (ψ : M.carrier → N.carrier), IsSurgeryExchange M.orientation N.orientation τ σ ψ

/-- An orientation-preserving homeomorphism that is a local diffeomorphism off finitely many
points, with differentials preserving orientation there. -/
def IsHomeomorphicOffPoints (M N : ClosedOrientedManifold 3) : Prop :=
  ∃ (h : M.carrier ≃ₜ N.carrier) (P : Set M.carrier), P.Finite ∧
    IsTopologicallyOrientationPreserving M.orientation N.orientation h ∧
    ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x ∧
      PreservesOrientation (differential (𝓡 3) (𝓡 3) h x).toLinearMap (M.orientation.orient x)
        (N.orientation.orient (h x))

/-- The manifold is, up to a homeomorphism off finitely many points, surgery on the sphere. -/
def HasSurgeryPresentation (M : ClosedOrientedManifold 3) : Prop :=
  ∃ N, IsSurgeryEquivalent orientedSphereThree N ∧ IsHomeomorphicOffPoints M N

/-- Every result of surgery on the manifold has a surgery presentation. -/
def IsSurgeryGood (M : ClosedOrientedManifold 3) : Prop :=
  ∀ N, IsSurgeryEquivalent M N → HasSurgeryPresentation N

end Canon

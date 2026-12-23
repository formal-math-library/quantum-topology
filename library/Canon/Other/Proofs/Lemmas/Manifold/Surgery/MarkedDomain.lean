import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Closed manifolds marked by a domain of space

A collared domain of space placed in a closed manifold marks it. What is left outside the domain is
a bordism from the empty surface to the boundary, and surgery on tubes missing the mark is surgery
inside that bordism.

## Main definitions

* `Canon.Manifold.CollaredDomain.IsPlacement`: a positive embedding of a neighbourhood of the
  domain;
* `Canon.Manifold.CollaredDomain.IsSurgeryStep`: surgery off the mark carrying one mark to
  another;
* `Canon.Manifold.CollaredDomain.IsOutside`: a bordism which is what the mark leaves.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier)

/-- A positive injective local diffeomorphism of some neighbourhood of the domain. -/
def IsPlacement (C : ClosedOrientedManifold 3) (f : EuclideanSpace ℝ (Fin 3) → C.carrier) :
    Prop :=
  ∃ V, IsOpen V ∧ D.carrier ⊆ V ∧ InjOn f V ∧ ∀ v ∈ V,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f v

/-- Some surgery along tubes whose cores miss the first mark carries it to the second one. -/
def IsSurgeryStep (C C' : ClosedOrientedManifold 3) (f : EuclideanSpace ℝ (Fin 3) → C.carrier)
    (f' : EuclideanSpace ℝ (Fin 3) → C'.carrier) : Prop :=
  ∃ (n : ℕ) (τ : Fin n → ℝ × ℂ → C.carrier) (σ : Fin n → ℝ × ℂ → C'.carrier)
    (ψ : C.carrier → C'.carrier), IsSurgeryExchange C.orientation C'.orientation τ σ ψ ∧
      Disjoint (f '' D.carrier) (tubeCores τ) ∧ ψ ∘ f =ᶠ[𝓝ˢ D.carrier] f'

/-- The map `j` identifies the bordism with the complement of the marked interior, and its collar
with the outer half of the collar of the domain. -/
structure IsOutside (x : Bordism (ClosedOrientedManifold.empty 2) S)
    (C : ClosedOrientedManifold 3) (f : EuclideanSpace ℝ (Fin 3) → C.carrier)
    (j : x.carrier → C.carrier) : Prop where
  injective : Injective j
  contMDiff : ContMDiff (collarModel 2) (𝓡 3) ∞ j
  isOrientationPreserving : IsOrientationPreserving x.orientation C.orientation j
  range_eq : range j = (f '' (D.carrier \ D.collarMap '' {p | p.2 = 0}))ᶜ
  comp_outCollar : ∀ y, j ∘ x.outCollar =ᶠ[𝓝 (y, 0)]
    fun p => f (D.collarMap (p.1, -halfLineCoord p.2))

end Canon.Manifold.CollaredDomain

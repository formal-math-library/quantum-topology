import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.ComponentSum
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle

/-!
# Boundary components and components of surfaces

The boundary of a compact surface has finitely many components, boundary points are local, and
the weight of a surface adds up over a clopen decomposition.
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary points of an open subspace are those of the space that lie in it. -/
theorem mem_manifoldBoundary_subtype_iff {n : ℕ} {U : Set X} (hU : IsOpen U) (x : U) :
    x ∈ manifoldBoundary n U ↔ (x : X) ∈ manifoldBoundary n X :=
  (mem_manifoldBoundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x).symm

/-- The boundary of a compact surface has finitely many components. -/
theorem IsTopologicalManifoldWithBoundary.finite_connectedComponents_boundary [CompactSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) :
    Finite (ConnectedComponents (manifoldBoundary 2 X)) :=
  h.boundary_circles.1

/-- A compact topological manifold has finitely many components. -/
theorem IsTopologicalManifoldWithBoundary.finite_connectedComponents {n : ℕ} [NeZero n]
    [CompactSpace X] (h : IsTopologicalManifoldWithBoundary n X) :
    Finite (ConnectedComponents X) := by
  have := h.locallyPathConnectedSpace
  exact Canon.finite_connectedComponents X

/-- The components of a space are those of a clopen set and those of its complement. -/
theorem natCard_connectedComponents_eq_add [Finite (ConnectedComponents X)] {A : Set X}
    (hA : IsClopen A) : Nat.card (ConnectedComponents X) =
      Nat.card (ConnectedComponents A) + Nat.card (ConnectedComponents (Aᶜ : Set X)) := by
  classical
  let U : Bool → Set X := fun b => bif b then A else Aᶜ
  have hU : ∀ b, IsClopen (U b) := fun b => by cases b <;> simp [U, hA, hA.compl]
  have hd : Pairwise (Disjoint on U) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [U, onFun, disjoint_compl_left, disjoint_compl_right]
  have hun : ⋃ b, U b = univ := eq_univ_of_forall fun x => mem_iUnion.2
    (if hx : x ∈ A then ⟨true, hx⟩ else ⟨false, hx⟩)
  let φ := ConnectedComponents.equivOfIsClopen hU hd hun
  have hfin : Finite (Σ b, ConnectedComponents (U b)) := Finite.of_equiv _ φ
  have : ∀ b, Finite (ConnectedComponents (U b)) := fun b =>
    Finite.of_injective (Sigma.mk (β := fun b => ConnectedComponents (U b)) b) sigma_mk_injective
  have := fun b => Fintype.ofFinite (ConnectedComponents (U b))
  rw [Nat.card_congr φ, Nat.card_sigma, Fintype.sum_bool]
  rfl

/-- The weight is additive over a clopen set and its complement. -/
theorem surfaceWeight_eq_add_of_isClopen [CompactSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) {A : Set X} (hA : IsClopen A) :
    surfaceWeight X = surfaceWeight A + surfaceWeight (Aᶜ : Set X) := by
  have := h.finite_connectedComponents
  exact finsum_connectedComponents_eq_add (fun Z _ => surfaceComplexity Z ^ 2)
    (fun _ _ _ _ e => by rw [surfaceComplexity_congr e]) hA

/-- Homeomorphic surfaces have the same weight. -/
theorem surfaceWeight_congr (e : X ≃ₜ Y) : surfaceWeight X = surfaceWeight Y :=
  finsum_connectedComponents_congr (fun Z _ => surfaceComplexity Z ^ 2)
    (fun Z _ => surfaceComplexity Z ^ 2) (fun _ _ _ _ e => by rw [surfaceComplexity_congr e]) e

end Canon

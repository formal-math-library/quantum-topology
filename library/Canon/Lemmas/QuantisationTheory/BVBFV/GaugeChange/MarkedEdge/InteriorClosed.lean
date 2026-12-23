/-
Closed clusters of a graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Faces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Split

/-!
# Closed clusters

A set of bulk vertices is a closed cluster of a graph when every insertion at them is joined to
another one at them.  For a glued graph this is the same as having no external insertion.

## Main definitions

* `QuantisationTheory.BVBFV.IsClosedCluster`: the property.

## Main results

* `QuantisationTheory.BVBFV.isClosedCluster_glueGraph_iff`: closed means no external insertion.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K : ℕ} {l : List (G.variables ι).Point} {τ : Fin K → V.Monomial}

/-- Every insertion at a vertex in `S` is joined to one at a vertex in `S`. -/
def IsClosedCluster (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (S : Finset (Fin K)) : Prop :=
  ∀ g : HalfEdge V G τ l, g.vertex ∈ S.disjSum ∅ →
    ∃ g', Γ g = Sum.inl g' ∧ g'.vertex ∈ S.disjSum ∅

variable {j o r : ℕ} (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  {S : Finset (Fin K)}

/-- An insertion of a cluster is at a vertex of it. -/
theorem vertex_clusterInsertion_mem (hS : ∀ v, e (Sum.inl v) ∈ S)
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    (clusterInsertion e (l := l) g).vertex ∈ S.disjSum ∅ := by
  rcases g with g | g
  · exact Finset.inl_mem_disjSum.2 (hS g.1)
  · exact g.1.elim0

/-- Another insertion is not at a vertex of the cluster. -/
theorem vertex_outerInsertion_notMem_cluster (hS : ∀ v, e (Sum.inr v) ∉ S)
    (g : HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    (outerInsertion e g).vertex ∉ S.disjSum ∅ := by
  rcases g with g | g
  · exact fun h => hS g.1 (Finset.inl_mem_disjSum.1 h)
  · exact fun h => absurd (Finset.inr_mem_disjSum.1 h) (Finset.notMem_empty _)

variable (s : {g // Q g = none} ≃ Fin r)
  {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- **A cluster of a glued graph is closed exactly when it has no external insertion.** -/
theorem isClosedCluster_glueGraph_iff (hin : ∀ v, e (Sum.inl v) ∈ S)
    (hout : ∀ v, e (Sum.inr v) ∉ S) (hP' : IsOuterGraph w P') :
    IsClosedCluster (glueGraph e s P') S ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    obtain ⟨g', hg', hmem⟩ := h (slotInsertion e s (Sum.inl i))
      (vertex_clusterInsertion_mem e hin _)
    rw [glueGraph_slotInsertion] at hg'
    rcases hPi : P' (Sum.inl i) with a | c <;> rw [hPi] at hg' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at hg'
    subst hg'
    rcases a with i' | g
    · exact (hP'.1 _ _ hPi).2.2.1 i i' rfl rfl
    · exact vertex_outerInsertion_notMem_cluster e hout g hmem
  · rintro rfl g hg
    obtain ⟨g | g, rfl⟩ := (insertionSplit e).surjective g
    · cases hQ : Q g with
      | none => exact (s ⟨g, hQ⟩).elim0
      | some g' =>
        exact ⟨clusterInsertion e g', glueGraph_internal e s hQ,
          vertex_clusterInsertion_mem e hin g'⟩
    · exact absurd hg (vertex_outerInsertion_notMem_cluster e hout g)

end QuantisationTheory.BVBFV

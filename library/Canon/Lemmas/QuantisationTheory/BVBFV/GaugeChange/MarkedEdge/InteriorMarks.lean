/-
The marks inside a cluster of a glued graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorClosed
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.HiddenLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ClusterOrder

/-!
# The marks inside a cluster

The edges of a glued graph with both ends in the cluster are the internal edges of the cluster,
one for each head.

## Main definitions

* `QuantisationTheory.BVBFV.clusterHeads`: the heads of the internal edges.
* `QuantisationTheory.BVBFV.clusterEdges`: their vertices, head first.

## Main results

* `QuantisationTheory.BVBFV.joinEdges_eq_clusterEdges`: these are the joins of the cluster.
* `QuantisationTheory.BVBFV.sum_markStrata_glueGraph`: **the marks inside a cluster.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

section Heads

variable {k : ℕ} {τ'' : Fin k → V.Monomial}
  (Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point)))

/-- The heads of the internal edges of a cluster, in order. -/
def clusterHeads : List (HalfEdge V G τ'' ([] : List (G.variables ι).Point)) :=
  (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter (isInternalHead Q)

/-- The vertices of the internal edges, head first, in order. -/
def clusterEdges : List (Fin k × Fin k) :=
  (clusterHeads Q).map fun g => (insertionVertex g, insertionVertex ((Q g).getD g))

/-- These are the joins of the cluster. -/
theorem joinEdges_eq_clusterEdges : joinEdges τ'' Q = clusterEdges Q := by
  rw [joinEdges, clusterEdges, clusterHeads, ← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr fun g _ => ?_
  rcases hQ : Q g with _ | g' <;> rcases hg : g.field with c | c <;>
    simp [isInternalHead, hQ, hg]

variable {Q}

/-- The heads are internal. -/
theorem exists_join_of_mem_clusterHeads {g : HalfEdge V G τ'' ([] : List (G.variables ι).Point)}
    (hg : g ∈ clusterHeads Q) : ∃ g', Q g = some g' ∧ g.field.isLeft = true := by
  have h := (List.mem_filter.1 hg).2
  simp only [isInternalHead, Bool.and_eq_true] at h
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨g', hg', h.2⟩

/-- No internal edge is a loop. -/
theorem clusterEdges_loopless (hQ : IsJoining V G τ'' ([] : List (G.variables ι).Point) Q) :
    ∀ e ∈ clusterEdges Q, e.1 ≠ e.2 :=
  joinEdges_eq_clusterEdges Q ▸ joinEdges_loopless hQ

end Heads

variable {K j o r : ℕ} {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

open Classical in
/-- **The marks inside a cluster are its internal edges.** -/
theorem sum_markStrata_glueGraph {A : Type*} [AddCommMonoid A] {S : InteriorStratum K}
    (hin : ∀ v, e (Sum.inl v) ∈ S.1) (hout : ∀ v, e (Sum.inr v) ∉ S.1)
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) (hw : ∀ g, w (s g) = g.1.field)
    (hP' : IsOuterGraph w P') (F : Fin (graphSlots V G τ l (glueGraph e s P')).length → A)
    (F' : Fin (clusterHeads Q).length → A)
    (hF : ∀ k i, (graphSlots V G τ l (glueGraph e s P')).get i =
      Sum.inr (clusterInsertion e ((clusterHeads Q).get k)) → F i = F' k) :
    ∑ i ∈ (edgeSlotSet (glueGraph e s P')).filter
        (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata (glueGraph e s P') i),
      F i = ∑ k, F' k := by
  set Γ := glueGraph e s P'
  have hinner : ∀ i, i ∈ (edgeSlotSet Γ).filter
      (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i) →
      ∃ k, (graphSlots V G τ l Γ).get i =
        Sum.inr (clusterInsertion e ((clusterHeads Q).get k)) := by
    intro i hi
    obtain ⟨hi, hT⟩ := Finset.mem_filter.1 hi
    obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨hv, hv'⟩ := (mem_markStrata_iff hget hg _).1 hT
    rcases slot_or_internal e s g with ⟨b, rfl⟩ | ⟨h, h', rfl, hh⟩
    · exfalso
      rw [show Γ (slotInsertion e s b) = _ from glueGraph_slotInsertion e s b] at hg
      rcases hb : P' b with b' | c <;> rw [hb] at hg <;> simp at hg
      subst hg
      rcases b with c | g
      · rcases b' with c' | g'
        · exact (hP'.1 _ _ hb).2.2.1 c c' rfl rfl
        · exact vertex_outerInsertion_notMem_cluster e hout g' hv'
      · exact vertex_outerInsertion_notMem_cluster e hout g hv
    · have hmem : Sum.inr (clusterInsertion e h) ∈ graphSlots V G τ l Γ :=
        hget ▸ List.get_mem _ _
      have hfac : HalfEdge.hasFactor Γ (clusterInsertion e (l := l) h) = true := by
        simpa [graphSlots, mem_insertionList] using hmem
      rw [HalfEdge.hasFactor, show Γ (clusterInsertion e (l := l) h) = _ from
        glueGraph_internal e s hh] at hfac
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 (show h ∈ clusterHeads Q from
        List.mem_filter.2 ⟨mem_insertionList h, by
          simp only [isInternalHead, hh, Option.isSome_some, Bool.true_and]
          simpa using hfac⟩)
      exact ⟨k, hk ▸ hget⟩
  choose d hd using hinner
  refine Finset.sum_bij d (fun i hi => Finset.mem_univ _) (fun i hi i' hi' he => ?_)
    (fun k _ => ?_) fun i hi => hF _ _ (hd i hi)
  · exact List.nodup_iff_injective_get.1 (nodup_graphSlots _)
      ((hd i hi).trans (he ▸ (hd i' hi').symm))
  · obtain ⟨h', hg, hl⟩ := exists_join_of_mem_clusterHeads ((clusterHeads Q).get_mem k)
    have hmem : Sum.inr (clusterInsertion e ((clusterHeads Q).get k)) ∈ graphSlots V G τ l Γ :=
      (splitFactorSlots_perm e s hQ hw hP').subset (List.mem_append_right _ (List.mem_map.2
        ⟨Sum.inr ((clusterHeads Q).get k), List.mem_append_right _
          (List.mem_map_of_mem ((clusterHeads Q).get_mem k)), rfl⟩))
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    have hglue : Γ (clusterInsertion e ((clusterHeads Q).get k)) =
        Sum.inl (clusterInsertion e h') :=
      glueGraph_internal e s hg
    have hi' : i ∈ (edgeSlotSet Γ).filter
        (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata Γ i) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, hi, hglue⟩,
        (mem_markStrata_iff hi hglue _).2 ⟨vertex_clusterInsertion_mem e hin _,
          vertex_clusterInsertion_mem e hin _⟩⟩
    have hk := (hd i hi').symm.trans hi
    exact ⟨i, hi', List.nodup_iff_injective_get.1 (nodup_insertionList.filter _)
      ((insertionSplit e).injective.comp Sum.inl_injective (Sum.inr.inj hk))⟩

end QuantisationTheory.BVBFV

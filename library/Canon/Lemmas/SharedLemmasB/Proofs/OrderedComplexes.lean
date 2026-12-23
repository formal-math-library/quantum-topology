import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT

/-!
# The simplices of an ordered triangulation

An ordered triangulation is a simplicial complex with ordered simplices on the numbers of its
vertices, with the same simplices and with the same edges of simplices.

## Main results

* `SharedLemmasB.exists_simplex_equiv`: the simplices of an ordered triangulation and their edges.
-/

namespace SharedLemmasB

/-- **Edges of simplices.**  The simplices of an ordered triangulation are those of an ordered
complex on the numbers of its vertices: they are the same increasing sequences of vertices, and the
edge between two vertices of a simplex is the same. -/
theorem exists_simplex_equiv {M : Type*} [TopologicalSpace M] (T : OrderedTriangulation M) :
    ∃ (K : Canon.OrderedSimplicialComplex (Fin T.card)) (e : ∀ k, T.Simplex k ≃ K.Simplex k),
      (∀ s, s ∈ K.faces ↔ s.map T.vertex ∈ T.complex.faces) ∧ (∀ k σ, (e k σ).1 = σ.1) ∧
        ∀ (k : ℕ) (σ : T.Simplex k) (i j : Fin (k + 1)) (h : i < j),
          e 1 (σ.edge i j h) = (e k σ).edge i j h := by
  have hpair : ∀ {s : Finset (Fin T.card)}, s.map T.vertex ∈ T.complex.faces → ∀ v ∈ s, ∀ w ∈ s,
      ({v, w} : Finset _).map T.vertex ∈ T.complex.faces := fun hs v hv w hw =>
    T.complex.down_closed hs
      (Finset.map_subset_map.2 (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)))
      (by simp)
  let K : Canon.OrderedSimplicialComplex (Fin T.card) :=
    { faces := {s | s.map T.vertex ∈ T.complex.faces}
      isRelLowerSet_faces := fun s hs =>
        ⟨Finset.map_nonempty.1 (T.complex.nonempty_of_mem_faces hs), fun t ht hn =>
          T.complex.down_closed hs (Finset.map_subset_map.2 ht) hn.map⟩
      singleton_mem := fun v => by
        rw [Set.mem_ofPred_eq, Finset.map_singleton]
        exact (@monoEquivOfFin T.complex.vertices _ T.vertexOrder T.card rfl v).2
      rel := fun a b => a < b ∧ ({a, b} : Finset _).map T.vertex ∈ T.complex.faces
      mem_of_rel := fun h => h.2
      rel_irrefl := fun v h => lt_irrefl v h.1
      rel_trans := fun hs u hu v _ w hw h h' => ⟨h.1.trans h'.1, hpair hs u hu w hw⟩
      rel_or_rel := fun hs v hv w hw hne => hne.lt_or_gt.imp (⟨·, hpair hs v hv w hw⟩)
        (⟨·, hpair hs w hw v hv⟩) }
  exact ⟨K, fun k => Equiv.subtypeEquivRight fun f => ⟨fun h => ⟨fun i j hij => ⟨h.1 hij,
    hpair h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩, h.2⟩,
    fun h => ⟨fun i j hij => (h.1 i j hij).1, h.2⟩⟩, fun _ => Iff.rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

end SharedLemmasB

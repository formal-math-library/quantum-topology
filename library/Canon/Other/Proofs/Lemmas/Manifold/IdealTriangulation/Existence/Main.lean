import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Initial
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.RemovalBoundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Stuck

/-!
# Ideal triangulations exist

A marked surface in which every component and every boundary circle has a marked point has an
ideal triangulation, unless some component is a sphere with at most two marked points or a disc
with at most two marked points, all on its boundary. A triangulation with more marked points
loses the superfluous ones one by one.

## Main results

* `Canon.nonempty_idealTriangulation_or_exceptional`
* `Canon.MarkedSurface.IsPuncturedBordered.nonempty_idealTriangulation_or_exceptional`
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} {V : Finset S.carrier}

/-- Some superfluous vertex is joined by an edge to a marked point. -/
lemma exists_isRemovalSite (T : IdealTriangulation (S.withMarked V)) (hM : S.marked ⊆ V)
    (hc : ∀ x, ∃ p ∈ S.marked, p ∈ connectedComponent x)
    (hloop : ∀ i, T.edge i 0 = T.edge i 1 → T.edge i 0 ∈ S.marked) {u : S.carrier} (hu : u ∈ V)
    (hu' : u ∉ S.marked) : ∃ v, T.IsRemovalSite S.marked v := by
  by_contra hno
  push Not at hno
  have key : ∀ i, T.edge i 0 ∈ S.marked ↔ T.edge i 1 ∈ S.marked := fun i =>
    ⟨fun h0 => by_contra fun h1 => hno (T.edge i 1)
      ⟨(T.edge i).one_mem, h1, hloop, i, .inr ⟨rfl, h0⟩⟩,
    fun h1 => by_contra fun h0 => hno (T.edge i 0)
      ⟨(T.edge i).zero_mem, h0, hloop, i, .inl ⟨rfl, h1⟩⟩⟩
  -- the vertices of a face are all marked or none
  have hstep : ∀ f n, (T.face f (stdTriangleVertex n) ∈ S.marked ↔
      T.face f (stdTriangleVertex (n + 1)) ∈ S.marked) := fun f n => by
    rcases T.edge_ends_eq f n with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
    exacts [key _, (key _).symm]
  have hface : ∀ f n, (T.face f (stdTriangleVertex n) ∈ S.marked ↔
      T.face f (stdTriangleVertex 0) ∈ S.marked) := fun f n => by
    fin_cases n
    exacts [Iff.rfl, (hstep f 0).symm, (hstep f 1).symm.trans (hstep f 0).symm]
  let F : Set (Fin T.numFaces) := {f | T.face f (stdTriangleVertex 0) ∈ S.marked}
  have hF : ∀ p q : Fin T.numFaces × Fin 3,
      T.side p.1 p.2 = T.side q.1 q.2 → p.1 ∈ F → q.1 ∈ F := fun p q h hp => by
    by_cases hpq : p = q
    · exact hpq ▸ hp
    show T.face q.1 (stdTriangleVertex 0) ∈ S.marked
    rw [← hface q.1 (q.2 + 1), ← T.face_vertex_eq_of_side_eq hpq h]
    exact (hface p.1 p.2).2 hp
  obtain ⟨p, hp, hpu⟩ := hc u
  obtain ⟨⟨f, n⟩, hfn⟩ := T.exists_corner_of_mem_marked
    (show p ∈ (S.withMarked V).marked from hM hp)
  have hpA : p ∈ ⋃ f ∈ F, T.face f '' stdTriangle :=
    mem_biUnion (x := f) (show f ∈ F from (hface f _).1 (hfn ▸ hp))
      (hfn ▸ mem_image_of_mem _ (stdTriangleVertex_mem _))
  obtain ⟨g, hg, z, hz, hzu⟩ := mem_iUnion₂.1 ((T.isClopen_faces hF).connectedComponent_subset hpA
    (connectedComponent_eq hpu ▸ mem_connectedComponent))
  obtain ⟨m, rfl⟩ := (T.face_mem_marked_iff hz).1
    (hzu ▸ hu : T.face g z ∈ (S.withMarked V).marked)
  exact hu' (hzu ▸ (hface g m).2 hg)

open scoped Classical in
/-- A removal site is removed or shows an exceptional component. -/
lemma IsRemovalSite.exists_remove_or_exceptional {v : S.carrier}
    {T : IdealTriangulation (S.withMarked V)} (h : T.IsRemovalSite S.marked v)
    (hM : S.marked ⊆ V)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    (∃ T' : IdealTriangulation (S.withMarked (V.erase v)),
      ∀ i, T'.edge i 0 = T'.edge i 1 → T'.edge i 0 ∈ S.marked) ∨
      S.HasExceptionalComponent := by
  generalize hn : 3 - (T.edgesAt v).ncard = n
  induction n generalizing T with
  | zero =>
    refine .inl ?_
    by_cases hv : v ∈ S.boundary
    · exact h.exists_remove_boundary hM hb hv (by omega)
    · refine h.exists_remove_interior ?_ (by omega)
      rwa [MarkedSurface.boundary, ← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at hv
  | succ n ih =>
    rcases h.exists_raise_or_exceptional hM (by omega) with ⟨T', h', hc⟩ | he
    · exact ih h' (by omega)
    · exact .inr he

end IdealTriangulation

/-- **Ideal triangulations exist**: when every component and every boundary circle has a marked
point, there is one unless a component is a sphere with at most two marked points or a disc with
at most two, all on its boundary. -/
theorem nonempty_idealTriangulation_or_exceptional (S : MarkedSurface)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (hc : ∀ x, ∃ p ∈ S.marked, p ∈ connectedComponent x) :
    Nonempty (IdealTriangulation S) ∨ ∃ x,
      (Nonempty (connectedComponent x ≃ₜ TwoSphere) ∧ connectedComponent x ⊆ S.interior ∧
          ((S.marked : Set S.carrier) ∩ connectedComponent x).ncard ≤ 2) ∨
        (Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
          (S.marked : Set S.carrier) ∩ connectedComponent x ⊆ S.boundary ∧
          ((S.marked : Set S.carrier) ∩ connectedComponent x).ncard ≤ 2) := by
  classical
  obtain ⟨V, T, hV, hT⟩ := MarkedSurface.exists_idealTriangulation_superset S
  have hloop : ∀ i, T.edge i 0 = T.edge i 1 → T.edge i 0 ∈ S.marked :=
    fun i h => absurd h (hT i)
  clear hT
  induction V using Finset.strongInduction with
  | _ V ih =>
    by_cases heq : V = S.marked
    · subst heq
      exact .inl ⟨T⟩
    obtain ⟨u, hu, hu'⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.2 ⟨hV, Ne.symm heq⟩)
    obtain ⟨v, hv⟩ := T.exists_isRemovalSite hV hc hloop hu hu'
    rcases hv.exists_remove_or_exceptional hV hb with ⟨T', hT'⟩ | he
    · exact ih _ (Finset.erase_ssubset hv.mem) T'
        (fun p hp => Finset.mem_erase.2 ⟨fun e => hv.notMem (e ▸ hp), hV hp⟩) hT'
    · exact .inr he

/-- A connected punctured bordered surface has an ideal triangulation unless it is closed or is a
disc with at most two marked points, all on its boundary. -/
theorem MarkedSurface.IsPuncturedBordered.nonempty_idealTriangulation_or_exceptional
    {S : MarkedSurface} [ConnectedSpace S.carrier] (hS : S.IsPuncturedBordered) :
    Nonempty (IdealTriangulation S) ∨ S.boundary = ∅ ∨
      (Nonempty (S.carrier ≃ₜ closedBall (0 : ℂ) 1) ∧ S.BoundaryMarked ∧ S.marked.card ≤ 2) := by
  obtain ⟨p, hp⟩ := hS.1
  rcases Canon.nonempty_idealTriangulation_or_exceptional S hS.2
      (fun x => ⟨p, hp, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩) with h | ⟨x, h⟩
  · exact .inl h
  rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, ncard_coe_finset] at h
  rcases h with ⟨-, hi, -⟩ | ⟨⟨e⟩, hb, hc⟩
  · refine .inr (.inl (eq_empty_of_forall_notMem fun y hy => ?_))
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hi (mem_univ y)) hy
  · exact .inr (.inr ⟨⟨(Homeomorph.Set.univ _).symm.trans e⟩, hb, hc⟩)

end Canon

end

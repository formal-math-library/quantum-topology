/-
The number of arcs of a triangulated surface with marked points.
-/
import Canon.Cluster.SurfaceMatrix
import Canon.Lemmas.Cluster.MutationFinite.BorderedSurface

/-!
# The rank of a bordered surface with marked points

Let a compact surface of genus `g` with `b` boundary circles be triangulated with `p` vertices in
its interior and `c` on its boundary. Each boundary vertex is the start of exactly one boundary
edge, so there are `c` boundary edges, and the Euler characteristic gives `6 g + 3 b + 3 p + c - 6`
other edges, the arcs (Fomin, Shapiro and Thurston, Proposition 2.10).

## Main results

* `Surface.IdealRealization.ncard_inter_boundary`: the boundary sides are as many as the added
  points on the boundary.
* `Surface.PuncturedIdealTriangulation.card_arc_add_six`: the number of arcs.
* `Surface.PuncturedIdealTriangulation.card_arc_eq`: it does not depend on the triangulation.
-/

open Set Topology
open scoped Manifold

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The end corner of a boundary side is glued to the start corner of a boundary side: the
following corners around the vertex do not close up, since the first one follows no corner. -/
theorem exists_isBoundarySide_quot_eq [Finite F] (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (hb : IsBoundarySide side f k) : ∃ q : F × Fin 3, IsBoundarySide side q.1 q.2 ∧
      Quot.mk (CornerGlued side) q = Quot.mk (CornerGlued side) (f, k + 1) := by
  by_contra hno
  push Not at hno
  have h3 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have hnext : ∀ q : {q // Relation.ReflTransGen (CornerGlued side) (f, k + 1) q},
      ∃ r : {q // Relation.ReflTransGen (CornerGlued side) (f, k + 1) q},
        CornerGlued side q.1 r.1 := fun ⟨q, hq⟩ => by
    have he : Quot.mk (CornerGlued side) q = Quot.mk (CornerGlued side) (f, k + 1) := by
      clear hno
      induction hq with
      | refl => rfl
      | tail _ h ih => exact (Quot.sound h).symm.trans ih
    have hqb : ¬ IsBoundarySide side q.1 q.2 := fun h => hno q h he
    rw [IsBoundarySide] at hqb
    push Not at hqb
    obtain ⟨p, hp, hne⟩ := hqb
    have hc : CornerGlued side q (p.1, p.2 + 1) := by
      rw [CornerGlued, h3]
      exact ⟨hne.symm, hp.symm⟩
    exact ⟨⟨_, hq.tail hc⟩, hc⟩
  choose g hg using hnext
  have hinj : Function.Injective g := fun q q' h => by
    have h1 := hg q
    have h2 := hg q'
    rw [← h] at h2
    rcases hs (q.1.1, q.1.2) (q'.1.1, q'.1.2) ((g q).1.1, (g q).1.2 + 2)
      (h1.2.trans h2.2.symm) h2.2 with h | h | h
    exacts [Subtype.ext h, absurd h h2.1, absurd h h1.1]
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective hinj ⟨(f, k + 1), .refl⟩
  have h := hg q
  rw [hq, CornerGlued, h3] at h
  exact h.1 (hb _ h.2)

/-- **The boundary sides and the vertices on the boundary.** If triangles are glued to the
complement of a finite set `P` in a compact surface, the boundary sides are as many as the points of
`P` on the boundary: each of these is the start of one of them. -/
theorem ncard_inter_boundary [hs : Fact (SideLeTwo side)] [Finite F] {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) 1 K] {P : Set K} {j : IdealRealization side → K} (hP : P.Finite)
    (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) :
    (P ∩ (𝓡∂ 2).boundary K).ncard =
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} := by
  refine le_antisymm ?_ (card_isBoundarySide_le_ncard hP hj hr)
  let c : {p : F × Fin 3 // IsBoundarySide side p.1 p.2} → K := fun s => cornerLimit hP hj hr s.1
  have hsub : P ∩ (𝓡∂ 2).boundary K ⊆ range c := by
    rintro y ⟨hyP, hy⟩
    -- the point lies in the closure of a boundary side
    obtain ⟨s, hys⟩ : ∃ s : {p : F × Fin 3 // IsBoundarySide side p.1 p.2},
        y ∈ closure (j '' sideSet side s.1.1 s.1.2) := by
      by_contra hno
      push Not at hno
      obtain ⟨y', ⟨hy's, hy'P⟩, hne, hb⟩ := exists_mem_ne_and_mem_boundary_iff y
        (Filter.inter_mem ((isClosed_iUnion_of_finite fun s : {p : F × Fin 3 //
          IsBoundarySide side p.1 p.2} => isClosed_closure (s := j '' sideSet side s.1.1
            s.1.2)).isOpen_compl.mem_nhds (by simpa using hno))
          ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h : y ∈ P \ {y} => h.2 rfl))
      obtain ⟨z, rfl⟩ : y' ∈ range j := hr ▸ fun h => hy'P ⟨h, hne⟩
      obtain ⟨g, x, rfl⟩ := exists_rep z
      obtain ⟨i, hi, hbi⟩ := (mk_mem_boundary_iff g x).1 ((apply_mem_boundary_iff hj _).1 (hb.2 hy))
      exact hy's (mem_iUnion.2 ⟨⟨(g, i), hbi⟩, subset_closure ⟨_, ⟨x, hi, rfl⟩, rfl⟩⟩)
    rcases closure_image_sideSet_subset hP hj hr _ _ hys with rfl | rfl | ⟨z, -, rfl⟩
    · exact ⟨s, rfl⟩
    · obtain ⟨q, hq, h⟩ := exists_isBoundarySide_quot_eq hs.out s.2
      exact ⟨⟨q, hq⟩, cornerLimit_eq_of_quot_eq hP hj hr h⟩
    · exact absurd hyP (hr.subset (mem_range_self z))
  calc _ ≤ (range c).ncard := ncard_le_ncard hsub (finite_range c)
    _ ≤ _ := by
      rw [← image_univ]
      exact (ncard_image_le finite_univ).trans (ncard_univ _).le

end IdealRealization

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {M : Set S} {F E : Type*}

/-- **The rank is an invariant.** The ideal triangulations of a surface with marked points all have
the same number of arcs. -/
theorem card_arc_eq {F' E' : Type*} (T : PuncturedIdealTriangulation S M F E)
    (T' : PuncturedIdealTriangulation S M F' E') : Nat.card T.Arc = Nat.card T'.Arc := by
  have h1 := T.toIdealTriangulation.card_edges_eq_card_edges T'.toIdealTriangulation
  have h2 := T.toIdealTriangulation.card_connectedComponents_boundary.symm.trans
    T'.toIdealTriangulation.card_connectedComponents_boundary
  have h3 : Nat.card E = Nat.card T.Arc + _ := T.toIdealTriangulation.card_edges_eq_add
  have h4 : Nat.card E' = Nat.card T'.Arc + _ := T'.toIdealTriangulation.card_edges_eq_add
  omega

/-- **The rank of a surface with marked points** (Fomin, Shapiro and Thurston, Proposition 2.10).
An ideal triangulation of a compact surface of genus `g` with `b` boundary circles, `p` marked
points in its interior and `c` on its boundary has `6 g + 3 b + 3 p + c - 6` arcs. -/
theorem card_arc_add_six [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] (T : PuncturedIdealTriangulation S M F E) {g b : ℕ}
    (hS : IsOfType S g b 0) :
    Nat.card T.Arc + 6 = 6 * g + 3 * b + 3 * (M ∩ (𝓡∂ 2).interior S).ncard +
      (M ∩ (𝓡∂ 2).boundary S).ncard := by
  have := T.finite_faces
  have := T.toIdealTriangulation.finite_edges
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have := T.compactSpace
  have hM := T.finite_punctures
  let j : IdealRealization T.side → S := fun z => (T.toIdealTriangulation.toHomeomorph z).1
  have hj : IsOpenEmbedding j := hM.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    T.toIdealTriangulation.toHomeomorph.isOpenEmbedding
  have hr : range j = Mᶜ :=
    (T.toIdealTriangulation.toHomeomorph.surjective.range_comp Subtype.val).trans
      Subtype.range_coe_subtype
  -- the interior of the glued triangles is the interior of the surface without its marked points
  have hint (z : IdealRealization T.side) :
      j z ∈ (𝓡∂ 2).interior S ↔ z ∈ (𝓡∂ 2).interior (IdealRealization T.side) := by
    rw [← (𝓡∂ 2).compl_boundary, ← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_compl_iff,
      IdealRealization.apply_mem_boundary_iff hj]
  let C : Set ((𝓡∂ 2).interior S) := Subtype.val ⁻¹' M
  have hC : C.ncard = (M ∩ (𝓡∂ 2).interior S).ncard := by
    rw [← ncard_image_of_injective C Subtype.val_injective, Subtype.image_preimage_coe, inter_comm]
  have hrange : range (fun z : (𝓡∂ 2).interior (IdealRealization T.side) => j z) =
      range fun x : ↥Cᶜ => (x.1.1 : S) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨⟨j z, (hint z).2 z.2⟩, hr.subset (mem_range_self z.1)⟩, rfl⟩
    · rintro ⟨⟨⟨x, hx⟩, hxM⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hr.symm.subset hxM
      exact ⟨⟨z, (hint z).1 hx⟩, rfl⟩
  have h1 : 2 * g + (b + 0 + C.ncard) + Nat.card E = 2 * Nat.card F + 2 :=
    IdealRealization.two_mul_add_card_of_isOfType_interior T.side_surjective
      (((hS.interior (𝓡∂ 2) finrank_euclideanSpace_fin).compl_finite
        (hM.preimage Subtype.val_injective.injOn : C.Finite)).of_homeomorph
          ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
            ((Homeomorph.setCongr hrange.symm).trans
              (hj.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.symm)))
  let d := Nat.card {e : E // ∃! p : F × Fin 3, T.side p.1 p.2 = e}
  have h2 : (M ∩ (𝓡∂ 2).boundary S).ncard = d :=
    (IdealRealization.ncard_inter_boundary hM hj hr).trans
      IdealRealization.card_isBoundarySide_eq_card_existsUnique
  have h3 : 3 * Nat.card F = 2 * Nat.card T.Arc + d := T.toIdealTriangulation.three_mul_card_faces
  have h4 : Nat.card E = Nat.card T.Arc + d := T.toIdealTriangulation.card_edges_eq_add
  omega

end PuncturedIdealTriangulation

end Surface

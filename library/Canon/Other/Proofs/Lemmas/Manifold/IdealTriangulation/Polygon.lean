import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Scheme
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Merge

/-!
# A triangulated bordered surface as one polygon

The scheme of triangles of an ideal triangulation with all marked points on the boundary presents
the surface, with the sides on boundary edges free. Turning about a vertex never comes back, so
the ends of the interior edges can be slid apart and the triangles merged: a connected surface is
one polygon with the glued sides disjoint arcs, their ends avoiding finitely many given points.

## Main results

* `Canon.IdealTriangulation.isPresentation_scheme`: the presentation by triangles;
* `Canon.IdealTriangulation.exists_polygon`: the surface as one separated polygon;
* `Canon.MarkedSurface.exists_polygon`: the same for every connected surface with boundary.
-/

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The letter of a side of a face. -/
def sideLetter (c : Fin T.numFaces × Fin 3) : Fin T.numEdges × Bool :=
  (T.side c.1 c.2, T.sense c.1 c.2)

lemma injective_sideLetter : Function.Injective T.sideLetter := fun _ _ h =>
  T.eq_of_side_sense_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma mem_word_scheme {f : Fin T.numFaces} {a : Fin T.numEdges × Bool} :
    a ∈ T.scheme.word f ↔ ∃ k, T.sideLetter (f, k) = a :=
  List.mem_ofFn

lemma hasSide_scheme_iff {a : Fin T.numEdges × Bool} :
    T.scheme.HasSide a ↔ ∃ c, T.sideLetter c = a := by
  simp [PolygonScheme.HasSide, mem_word_scheme, Prod.exists]

/-- The scheme of triangles is simple. -/
lemma isSimple_scheme : T.scheme.IsSimple where
  nodup f := List.nodup_ofFn.2 fun _ _ h => (Prod.mk.inj (T.injective_sideLetter h)).2
  eq_of_mem f g a hf hg := by
    obtain ⟨k, rfl⟩ := T.mem_word_scheme.1 hf
    obtain ⟨l, hl⟩ := T.mem_word_scheme.1 hg
    exact ((Prod.mk.inj (T.injective_sideLetter hl)).1).symm
  two_le f := by simp

/-- A side is glued when a second side is on its edge. -/
lemma isGlued_sideLetter_iff {c : Fin T.numFaces × Fin 3} :
    T.scheme.IsGlued (T.sideLetter c) ↔ ∃ d, d ≠ c ∧ T.side d.1 d.2 = T.side c.1 c.2 := by
  refine ⟨fun h => ?_, fun ⟨d, hd, he⟩ => ⟨T.hasSide_scheme_iff.2 ⟨c, rfl⟩,
    T.hasSide_scheme_iff.2 ⟨d, Prod.ext he (T.sense_eq_not hd he)⟩⟩⟩
  obtain ⟨d, hd⟩ := T.hasSide_scheme_iff.1 h.2
  exact ⟨d, fun e => by simp [e, sideLetter, flipSide] at hd, congrArg Prod.fst hd⟩

lemma isInterior_of_isGlued {c : Fin T.numFaces × Fin 3}
    (h : T.scheme.IsGlued (T.sideLetter c)) : (T.edge (T.side c.1 c.2)).IsInterior := by
  refine (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_
  obtain ⟨d, hd, he⟩ := T.isGlued_sideLetter_iff.1 h
  obtain ⟨x, hx⟩ := ncard_eq_one.1 (T.ncard_boundary _ hb)
  exact hd ((hx.subset he : d = x).trans (hx.subset rfl : c = x).symm)

lemma isBoundary_of_not_isGlued {c : Fin T.numFaces × Fin 3}
    (h : ¬T.scheme.IsGlued (T.sideLetter c)) : (T.edge (T.side c.1 c.2)).IsBoundary := by
  refine (T.edge _).isInterior_or_isBoundary.resolve_left fun hi => h ?_
  obtain ⟨a, b, hab, he⟩ := ncard_eq_two.1 (T.ncard_interior _ hi)
  refine T.isGlued_sideLetter_iff.2 ?_
  rcases eq_or_ne a c with rfl | ha
  · exact ⟨b, hab.symm, he.superset (by simp : b ∈ ({a, b} : Set _))⟩
  · exact ⟨a, ha, he.superset (by simp : a ∈ ({a, b} : Set _))⟩

/-- The side after a side is the next side of its face. -/
lemma exists_eq_of_follows {a b : Fin T.numEdges × Bool} (h : T.scheme.Follows a b) :
    ∃ f k, T.sideLetter (f, k) = a ∧ T.sideLetter (f, k + 1) = b := by
  obtain ⟨f, v, n, hn⟩ := h
  have h0 := List.getElem_of_eq hn (i := 0) (by simp)
  have h1 := List.getElem_of_eq hn (i := 1) (by simp)
  simp only [List.getElem_rotate, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  subst h0 h1
  refine ⟨f, ⟨n % 3, Nat.mod_lt n (by norm_num)⟩, ?_, ?_⟩ <;>
    simp only [scheme, sideLetter, List.getElem_ofFn] <;>
    refine congrArg (fun k => (T.side f k, T.sense f k)) (Fin.ext ?_) <;>
    simp [Fin.val_add, Nat.add_comm]

/-- When all marked points lie on the boundary, sliding at the corners ends. -/
lemma wellFounded_chain_scheme (hb : S.BoundaryMarked) : WellFounded T.scheme.Chain := by
  have step : ∀ {y x}, T.scheme.Chain y x → ∀ {c d}, T.sideLetter c = x → T.sideLetter d = y →
      T.gluing.NextCorner c d := by
    intro y x h c d hc hd
    obtain ⟨f, k, hy, hx⟩ := T.exists_eq_of_follows h.2.2
    obtain rfl : d = (f, k) := T.injective_sideLetter (hd.trans hy.symm)
    refine ⟨?_, fun e => ?_⟩
    · show T.side f (k + 1) = T.side c.1 c.2
      rw [← hc] at hx
      exact congrArg Prod.fst hx
    · rw [← hc, ← e] at hx
      simp [flipSide, sideLetter] at hx
  have : Std.Irrefl (Relation.TransGen T.scheme.Chain) := ⟨fun x hx => by
    have key : ∀ {y x}, Relation.TransGen T.scheme.Chain y x → ∀ {c d}, T.sideLetter c = x →
        T.sideLetter d = y → Relation.TransGen T.gluing.NextCorner c d := by
      intro y x h
      induction h with
      | single h => exact fun hc hd => .single (step h hc hd)
      | tail _ h ih =>
        intro c d hc hd
        obtain ⟨e, he⟩ := T.hasSide_scheme_iff.1 h.1.1.1
        exact .head (step h hc he) (ih he hd)
    obtain ⟨c, hc⟩ : ∃ c, T.sideLetter c = x := by
      obtain ⟨y, -, h⟩ := Relation.TransGen.tail'_iff.1 hx
      exact T.hasSide_scheme_iff.1 h.2.1.1.1
    exact T.not_transGen_nextCorner hb c (key hx hc hc)⟩
  exact Subrelation.wf (Relation.TransGen.single)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen T.scheme.Chain))

/-- The boundary is covered by the closed boundary edges. -/
lemma exists_image_of_mem_boundary {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ i, (T.edge i).IsBoundary ∧ x ∈ (T.edge i).image := by
  classical
  set C : Set S.carrier := ⋃ i : {i // (T.edge i).IsBoundary}, (T.edge i).image with hCdef
  suffices h : x ∈ C by
    obtain ⟨⟨i, hi⟩, hm⟩ := mem_iUnion.1 h
    exact ⟨i, hi, hm⟩
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (T.edge i).continuousOn).isClosed
  by_contra hxC
  have hfin : IsClosed ((S.marked : Set S.carrier) \ {x}) :=
    (S.marked.finite_toSet.sdiff).isClosed
  obtain ⟨y, ⟨hyC, hym⟩, hy, hyx⟩ := exists_boundary_ne_mem_nhds hx
    ((hC.isOpen_compl.inter hfin.isOpen_compl).mem_nhds ⟨hxC, fun h => h.2 rfl⟩)
  rcases T.cover y with h | ⟨i, hi⟩ | ⟨f, hf⟩
  · exact hym ⟨h, hyx⟩
  · rcases (T.edge i).isInterior_or_isBoundary with h | h
    · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (h hi) hy
    · exact hyC (mem_iUnion.2 ⟨⟨i, h⟩, image_mono Ioo_subset_Icc_self hi⟩)
  · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (T.isInteriorPoint_of_mem_openFace (f := f) hf) hy

/-- **The triangles present the surface.** -/
theorem isPresentation_scheme {Y : Set S.carrier} (hY : Disjoint (S.marked : Set S.carrier) Y) :
    ∃ Φ : T.scheme.Realisation ≃ₜ S.carrier, T.scheme.IsPresentation Φ S.boundary Y := by
  obtain ⟨Φ, hΦ⟩ := T.exists_homeomorph_scheme
  have hpt : ∀ {c : Fin T.numFaces × Fin 3} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ∀ {p}, T.scheme.IsSidePoint (T.sideLetter c) s p ↔ Φ p = T.sidePoint c.1 c.2 s := by
    intro c s hs p
    have hc : T.scheme.IsSidePoint (T.sideLetter c) s
        (T.scheme.pt 1 c.1 (polygonPoint 3 ((c.2 : ℕ) + s))) :=
      ⟨c.1, c.2, T.isSide_scheme_iff.2 ⟨c.2, rfl, rfl⟩, by rw [length_word_scheme]⟩
    rw [← hΦ c.1 c.2 s hs, Φ.injective.eq_iff]
    exact ⟨fun h => T.isSimple_scheme.sidePoint_unique h hc, fun h => h ▸ hc⟩
  refine ⟨Φ, T.isSimple_scheme, fun p => ⟨fun hp => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, t, ht, hte⟩ := T.exists_image_of_mem_boundary hp
    obtain ⟨c, rfl⟩ := T.exists_side_eq i
    refine ⟨T.sideLetter c, if T.sense c.1 c.2 then t else 1 - t, fun hg => ?_, ?_, ?_⟩
    · obtain ⟨d, hd, he⟩ := T.isGlued_sideLetter_iff.1 hg
      obtain ⟨x, hx⟩ := ncard_eq_one.1 (T.ncard_boundary _ hi)
      exact hd ((hx.subset he : d = x).trans (hx.subset rfl : c = x).symm)
    · split_ifs
      exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    · refine (hpt ?_).2 ?_
      · split_ifs
        exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      · rw [← hte, sidePoint]
        split_ifs <;> simp
  · rintro ⟨a, s, ha, hs, hp⟩
    obtain ⟨c, rfl⟩ := T.hasSide_scheme_iff.1 hp.hasSide
    have hb := T.isBoundary_of_not_isGlued ha
    rw [(hpt hs).1 hp, sidePoint]
    have hs' : (if T.sense c.1 c.2 then s else 1 - s) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one' ℝ)]
      split_ifs
      exacts [hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    exact ((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).closure_subset_iff.2 hb
      (((T.edge _).continuousOn.mono (closure_Ioo (zero_ne_one' ℝ)).le).image_closure
        ⟨_, hs', rfl⟩)
  · intro a s p ha hs hp
    obtain ⟨c, rfl⟩ := T.hasSide_scheme_iff.1 ha.1
    have hsI : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    rw [(hpt hsI).1 hp, sidePoint]
    refine disjoint_left.1 hY ?_
    rcases hs with rfl | rfl <;> split_ifs <;>
      simp only [sub_zero, sub_self, Finset.mem_coe]
    exacts [(T.edge _).zero_mem, (T.edge _).one_mem, (T.edge _).one_mem, (T.edge _).zero_mem]

include T in
/-- **A connected bordered surface is one polygon**: the unglued sides make up the boundary, the
glued ones are disjoint arcs with ends off given finitely many points. -/
theorem exists_polygon [ConnectedSpace S.carrier] (hb : S.BoundaryMarked) {Y : Set S.carrier}
    (hY : Y.Finite) (hdisj : Disjoint (S.marked : Set S.carrier) Y) :
    ∃ (α : Type) (_ : Finite α) (P : PolygonScheme Unit α PUnit.{1})
      (Φ : P.Realisation ≃ₜ S.carrier), P.IsPresentation Φ S.boundary Y ∧ P.IsSeparated := by
  obtain ⟨Φ, hΦ⟩ := T.isPresentation_scheme hdisj
  obtain ⟨α, hα, Q, Ψ, hQ, hsep⟩ :=
    PolygonScheme.exists_separated_presentation hY hΦ (T.wellFounded_chain_scheme hb)
  obtain ⟨P, Θ, hP, hPs⟩ := hQ.exists_polygon hsep
  exact ⟨α, hα, P, Θ, hP, hPs⟩

end IdealTriangulation

/-- A connected surface with boundary is one polygon, the glued sides of which are disjoint arcs
with ends off given finitely many points. -/
theorem MarkedSurface.exists_polygon (S : MarkedSurface) [ConnectedSpace S.carrier]
    (hne : S.boundary.Nonempty) {Y : Set S.carrier} (hY : Y.Finite) :
    ∃ (α : Type) (_ : Finite α) (P : PolygonScheme Unit α PUnit.{1})
      (Φ : P.Realisation ≃ₜ S.carrier), P.IsPresentation Φ S.boundary Y ∧ P.IsSeparated := by
  obtain ⟨V, hb, hVY, -, ⟨T⟩⟩ := S.exists_boundaryMarks (fun x => by
    rwa [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]) hY
  have : ConnectedSpace (S.withMarked V).carrier := ‹ConnectedSpace S.carrier›
  exact T.exists_polygon hb hY hVY

end Canon

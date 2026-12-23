import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Facets
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.TriangleLink
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockData
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Link

/-!
# The strands over a triangle of a combinatorial 4-manifold

In the row of blocks an arc of the block of a 4-simplex joins the two strands of the simplex at
its triangle, and an arch joins the two strands of a tetrahedron at one triangle. As the link of a
triangle is connected, the strands at one triangle form one chain of arcs and arches.

## Main definitions

* `Canon.CraneYetter.arcSimplex`: the triangle of an arc of the block of a 4-simplex.

## Main results

* `Canon.CraneYetter.strandTriangle_arcEnd`: the ends of an arc are strands at its triangle;
* `Canon.CraneYetter.linked_iff_strandTriangle_eq`: chained strands are those at one triangle.
-/

noncomputable section

namespace Canon.CraneYetter

open OrderedSimplicialComplex

attribute [local instance high] instBEqOfDecidableEq

/-- The vertices of the triangle of an arc increase. -/
theorem strictMono_arcTriangle (a : Fin 10) : StrictMono (arcTriangle a) :=
  Fin.strictMono_iff_lt_succ.2 (by revert a; decide)

/-- Every triangle of a 4-simplex has an arc. -/
theorem exists_arcTriangle (q : Finset (Fin 5)) (hq : q.card = 3) :
    ∃ a, Finset.univ.image (arcTriangle a) = q := by
  revert q; decide

/-- The strands at the two ends of an arc omit from their bundles what its triangle omits. -/
theorem succAbove_strandFace_arcEnd (b : Bool) (a : Fin 10) (e : Bool) (i : Fin 3) :
    (fingerFace b (arcEnd b a e).1).succAbove
        ((strandFace (fingerSign b (arcEnd b a e).1) (arcEnd b a e).2).succAbove i) =
      arcTriangle a i := by
  revert b a e i; decide

/-- An arc leaves its block along a strand that points up and enters along one that points
down. -/
theorem strandUp_arcEnd (b : Bool) (a : Fin 10) (e : Bool) :
    strandUp (arcEnd b a e).2 = e := by
  revert b a e; decide

/-- A vertex off the triangle of an arc is opposite to the tetrahedron at one of its ends. -/
theorem exists_fingerFace_arcEnd (b : Bool) (a : Fin 10) (j : Fin 5)
    (hj : ∀ i, arcTriangle a i ≠ j) : ∃ e, fingerFace b (arcEnd b a e).1 = j := by
  revert b a j hj; decide

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}

/-- The sides of the tetrahedra are a paired row. -/
theorem isPairedRow_capRow (W : OrientedCombinatorialFourManifold V) :
    IsPairedRow (blockRow W) (capRow W) where
  perm := blockRow_perm_capRow W
  nodup := capRow_nodup
  mem := mem_blockRow
  even c := (idxOf_capRow c).1
  next c := (idxOf_capRow c).2

/-- The triangle of an arc of the block of a 4-simplex. -/
def arcSimplex (ξ : W.Simplex 4) (a : Fin 10) : W.Simplex 2 :=
  ξ.restrict (arcTriangle a) (strictMono_arcTriangle a)

/-- The ends of an arc are strands at its triangle. -/
theorem strandTriangle_arcEnd (ξ : W.Simplex 4) (a : Fin 10) (e : Bool) :
    strandTriangle W (fingerSide W ξ (arcEnd (isPositive W ξ) a e).1)
      (arcEnd (isPositive W ξ) a e).2 = arcSimplex ξ a := by
  rw [strandTriangle, fingerSide_eq]
  exact Subtype.ext (funext fun i => congrArg ξ.1 (succAbove_strandFace_arcEnd _ a e i))

/-- A triangle of a 4-simplex is that of one of its arcs. -/
theorem exists_arcSimplex_eq {ξ : W.Simplex 4} {F : W.Simplex 2}
    (h : F.vertices ⊆ ξ.vertices) : ∃ a, arcSimplex ξ a = F := by
  set q := Finset.univ.filter fun i => ξ.1 i ∈ F.vertices with hq
  have him : q.image ξ.1 = F.vertices := by
    ext v
    simp only [hq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (h hv)
    exact ⟨i, hv, rfl⟩
  obtain ⟨a, ha⟩ := exists_arcTriangle q (by
    rw [← Finset.card_image_of_injective q ξ.injective, him, F.card_vertices])
  refine ⟨a, Simplex.eq_of_vertices_eq ?_⟩
  rw [← him, ← ha, Finset.image_image]
  rfl

/-- Each triangle has a strand. -/
theorem surjective_strandTriangle :
    Function.Surjective fun z : (W.Simplex 3 × Bool) × Fin 4 => strandTriangle W z.1 z.2 :=
  fun F => by
    obtain ⟨ξ, hξ⟩ := W.exists_simplex_four_superset (g := F.vertices) F.2.2
    obtain ⟨a, ha⟩ := exists_arcSimplex_eq hξ
    exact ⟨(_, _), (strandTriangle_arcEnd ξ a false).trans ha⟩

/-- **The chains of strands.** Where the arcs of the row join the strands as the arcs of blocks,
two strands are chained exactly when they are at one triangle. -/
theorem linked_iff_strandTriangle_eq
    (B : RowArcs (blockRow W) (capRow W) strandUp (W.Simplex 4 × Fin 10))
    (hleft : ∀ ξ a, B.left (ξ, a) = (fingerSide W ξ (arcEnd (isPositive W ξ) a false).1,
      (arcEnd (isPositive W ξ) a false).2))
    (hright : ∀ ξ a, B.right (ξ, a) = (fingerSide W ξ (arcEnd (isPositive W ξ) a true).1,
      (arcEnd (isPositive W ξ) a true).2))
    (z z' : (W.Simplex 3 × Bool) × Fin 4) :
    strandTriangle W z.1 z.2 = strandTriangle W z'.1 z'.2 ↔ B.Linked z z' := by
  classical
  have hcons : ∀ {u w : (W.Simplex 3 × Bool) × Fin 4}, B.Linked u w →
      strandTriangle W u.1 u.2 = strandTriangle W w.1 w.2 := fun {u w} h => by
    induction h with
    | rel u w h =>
      rcases h with ⟨⟨ξ, a⟩, rfl, rfl⟩ | ⟨c, m, rfl, rfl⟩
      · rw [hleft, hright, strandTriangle_arcEnd, strandTriangle_arcEnd]
      · exact strandTriangle_rev c false m
    | refl u => rfl
    | symm u w _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun hzz => ?_, hcons⟩
  set F := strandTriangle W z.1 z.2 with hF
  -- a tetrahedron has one strand at the triangle on each side, and they are on one arch
  have same : ∀ u w : (W.Simplex 3 × Bool) × Fin 4, u.1.1 = w.1.1 →
      strandTriangle W u.1 u.2 = strandTriangle W w.1 w.2 → B.Linked u w := by
    rintro ⟨⟨τ, b⟩, m⟩ ⟨⟨τ', b'⟩, m'⟩ h hlab
    simp only at h hlab
    subst h
    have hface : ∀ i j : Fin 4, τ.face i = τ.face j → i = j := fun i j e => by
      have e' := congrArg Simplex.vertices e
      simp only [Simplex.vertices_face] at e'
      exact τ.injective
        ((Finset.erase_inj _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 e')
    have hinj : ∀ c, Function.Injective (strandFace c) := by decide
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · obtain rfl : m = m' := hinj _ (hface _ _ hlab)
      exact Relation.EqvGen.refl _
    · rw [strandTriangle_rev] at hlab
      obtain rfl : m = m'.rev := hinj _ (hface _ _ hlab)
      cases b
      · exact Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr ⟨τ, m', rfl, rfl⟩))
      · exact .rel _ _ (Or.inr ⟨τ, m'.rev, rfl, by rw [Fin.rev_rev]; rfl⟩)
  set arcStrand : W.Simplex 4 → Fin 10 → Bool → (W.Simplex 3 × Bool) × Fin 4 := fun ξ a e =>
    (fingerSide W ξ (arcEnd (isPositive W ξ) a e).1, (arcEnd (isPositive W ξ) a e).2)
    with harc
  have arc : ∀ ξ a e e', B.Linked (arcStrand ξ a e) (arcStrand ξ a e') := fun ξ a e e' => by
    have h : B.Linked (arcStrand ξ a false) (arcStrand ξ a true) :=
      .rel _ _ (Or.inl ⟨(ξ, a), hleft ξ a, hright ξ a⟩)
    cases e <;> cases e'
    exacts [.refl _, h, h.symm _ _, .refl _]
  -- a strand at the triangle lies in the tetrahedron of a vertex of the link
  have vertex : ∀ u : (W.Simplex 3 × Bool) × Fin 4, strandTriangle W u.1 u.2 = F →
      ∃ v : SimplicialComplex.linkVertices W.toAbstractSimplicialComplex F.vertices,
        u.1.1.vertices = insert v.1 F.vertices := by
    rintro ⟨⟨τ, b⟩, m⟩ hu
    have hv : F.vertices = τ.vertices.erase (τ.1 (strandFace b m)) := by
      rw [← hu, strandTriangle, Simplex.vertices_face]
    have hins : insert (τ.1 (strandFace b m)) F.vertices = τ.vertices := by
      rw [hv, Finset.insert_erase]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact ⟨⟨_, hv ▸ Finset.notMem_erase _ _, hins.symm ▸ τ.2.2⟩, hins.symm⟩
  -- a vertex of the link has a strand
  have strand : ∀ v : SimplicialComplex.linkVertices W.toAbstractSimplicialComplex F.vertices,
      ∃ u : (W.Simplex 3 × Bool) × Fin 4, strandTriangle W u.1 u.2 = F ∧
        u.1.1.vertices = insert v.1 F.vertices := fun v => by
    obtain ⟨τ, hτ⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 3) v.2.2
      (by rw [Finset.card_insert_of_notMem v.2.1, F.card_vertices])
    obtain ⟨i, -, hi⟩ :=
      Finset.mem_image.1 (show v.1 ∈ τ.vertices from hτ ▸ Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := (show ∀ i, ∃ m, strandFace true m = i by decide) i
    refine ⟨((τ, true), m), Simplex.eq_of_vertices_eq ?_, hτ⟩
    rw [strandTriangle, Simplex.vertices_face, hm, hi, hτ, Finset.erase_insert v.2.1]
  -- neighbours in the link share a 4-simplex
  have walk : ∀ {v v' : SimplicialComplex.linkVertices W.toAbstractSimplicialComplex F.vertices},
      (SimplicialComplex.linkGraph W.toAbstractSimplicialComplex F.vertices).Walk v v' →
      ∀ u w, strandTriangle W u.1 u.2 = F → strandTriangle W w.1 w.2 = F →
        u.1.1.vertices = insert v.1 F.vertices → w.1.1.vertices = insert v'.1 F.vertices →
        B.Linked u w := by
    intro v v' p
    induction p with
    | nil =>
      intro u w hu hw eu ew
      exact same u w (Simplex.eq_of_vertices_eq (eu.trans ew.symm)) (hu.trans hw.symm)
    | @cons a b c hab p ih =>
      intro u w hu hw eu ew
      obtain ⟨r, hr, er⟩ := strand b
      refine (?_ : B.Linked u r).trans _ _ _ (ih r w hr hw er ew)
      obtain ⟨hne, hfaces⟩ : a.1 ≠ b.1 ∧ insert a.1 (insert b.1 F.vertices) ∈ W.faces := by
        rw [SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj] at hab
        refine ⟨fun e => hab.1 (Subtype.ext e), hab.2.elim id fun h => ?_⟩
        rwa [Finset.insert_comm]
      obtain ⟨ξ, hξ⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 4) hfaces (by
        rw [Finset.card_insert_of_notMem (by simp [hne, a.2.1]),
          Finset.card_insert_of_notMem b.2.1, F.card_vertices])
      obtain ⟨t, ht⟩ := exists_arcSimplex_eq (ξ := ξ) (F := F)
        (hξ ▸ (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      have key : ∀ s ∈ ξ.vertices, s ∉ F.vertices → ∀ q : (W.Simplex 3 × Bool) × Fin 4,
          strandTriangle W q.1 q.2 = F → q.1.1.vertices = ξ.vertices.erase s →
          ∃ e, B.Linked q (arcStrand ξ t e) := by
        intro s hs hsF q hq eq
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨e, he⟩ := exists_fingerFace_arcEnd (isPositive W ξ) t j fun i h => hsF (by
          rw [← ht, ← h]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
        refine ⟨e, same _ _ (Simplex.eq_of_vertices_eq ?_)
          (hq.trans (ht.symm.trans (strandTriangle_arcEnd ξ t e).symm))⟩
        simp only [eq, harc, fingerSide_eq, Simplex.vertices_face, he]
      obtain ⟨e, he⟩ := key b.1 (hξ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        b.2.1 u hu (by
          rw [eu, hξ, Finset.insert_comm, Finset.erase_insert (by simp [hne.symm, b.2.1])])
      obtain ⟨e', he'⟩ := key a.1 (hξ ▸ Finset.mem_insert_self _ _) a.2.1 r hr (by
        rw [er, hξ, Finset.erase_insert (by simp [hne, a.2.1])])
      exact (he.trans _ _ _ (arc ξ t e e')).trans _ _ _ (he'.symm _ _)
  obtain ⟨v, hv⟩ := vertex z rfl
  obtain ⟨v', hv'⟩ := vertex z' hzz.symm
  obtain ⟨p⟩ := (W.connected_linkGraph_triangle F).preconnected v v'
  exact walk p z z' rfl hzz.symm hv hv'

end Canon.CraneYetter

end

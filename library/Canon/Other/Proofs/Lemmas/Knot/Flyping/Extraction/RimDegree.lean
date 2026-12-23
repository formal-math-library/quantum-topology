import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCoords
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Germ

/-!
# The graph of a cut surface at the points of its trace

The endpoints and letters of a trace are distinct points inside their edges of the link. At each
of them the graph of the cut surface has two boundary edges and one edge into the face of its
colour, along the ray of the trace, and at the other points of the link two boundary edges only.

## Main results

* `Canon.Flyping.FrameCells.Trace.points_injective`
* `Canon.Flyping.FrameCells.IsCut.card_end`, `Canon.Flyping.FrameCells.IsCut.card_letter`,
  `Canon.Flyping.FrameCells.IsCut.card_plain`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {D : Finset (Finset E)}

/-- An open face of embedded triangles lies in a closed one only with all its vertices. -/
theorem IsEmbedded.subset_of_mem_openFace (hD : IsEmbedded D id) {s t e b : Finset E} (hs : s ∈ D)
    (ht : t ∈ D) (hes : e ⊆ s) (hbt : b ⊆ t) {z : E} (hz : z ∈ openFace e)
    (hzb : z ∈ convexHull ℝ (b : Set E)) : e ⊆ b := by
  have hint := hD.convexHull_inter s hs t ht
    ⟨by simpa using convexHull_mono (coe_subset.2 hes) (openFace_subset_convexHull _ hz),
      by simpa using convexHull_mono (coe_subset.2 hbt) hzb⟩
  exact Canon.subset_of_mem_openFace (hD.affineIndependent t ht)
    ((Canon.subset_of_mem_openFace (hD.affineIndependent s hs) hes inter_subset_left hz
      (by simpa using hint)).trans inter_subset_right) hbt hz hzb

/-- A vertex of embedded triangles lies in a closed face only as one of its vertices. -/
theorem IsEmbedded.mem_of_mem_face (hD : IsEmbedded D id) {s b : Finset E} (hs : s ∈ D)
    (hbs : b ⊆ s) {x : E} (hx : x ∈ vertices D) (hxb : x ∈ convexHull ℝ (b : Set E)) : x ∈ b := by
  obtain ⟨t, ht, hxt⟩ := mem_vertices.1 hx
  exact hD.subset_of_mem_openFace ht hs (e := {x}) (by simpa using hxt) hbs
    (by rw [openFace_singleton]; rfl) hxb (mem_singleton_self x)

end Canon.PLDisc

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {M : Marks F}

namespace Trace

variable (Tr : S.Trace T M) {k k' : C × Bool} {i j : ℕ}

include Tr in
/-- An edge of the link has boundary edges along it. -/
theorem rimLength_pos : 0 < Tr.rimLength k := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h := Tr.rim_last k
  rw [h0, Tr.rim_zero k] at h
  have := S.link_injOn k (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl) h
  have := S.linkLength_pos k
  omega

/-- A step of the chain is in it. -/
theorem step_mem (hi : i < Tr.rimLength k) :
    ({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) ∈ chainEdges (Tr.rim k) (Tr.rimLength k) :=
  mem_image.2 ⟨i, mem_range.2 hi, rfl⟩

/-- The two ends of a step are distinct. -/
theorem rim_ne (hi : i < Tr.rimLength k) : Tr.rim k i ≠ Tr.rim k (i + 1) := fun h => by
  have := Tr.rim_injOn k (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) h
  omega

/-- The chain lies on the link. -/
theorem convexHull_subset_linkSet {e : Finset E}
    (he : e ∈ chainEdges (Tr.rim k) (Tr.rimLength k)) :
    convexHull ℝ (e : Set E) ⊆ S.linkSet := by
  intro y hy
  obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.1
    ((Tr.rim_space k).le (Set.mem_biUnion he hy))
  exact Set.mem_iUnion.2 ⟨k, Set.mem_biUnion hf hyf⟩

/-- A point of the chain is on the link. -/
theorem rim_mem_linkSet (hi : i ≤ Tr.rimLength k) : Tr.rim k i ∈ S.linkSet := by
  rcases hi.eq_or_lt with rfl | hi
  · have := Tr.rimLength_pos (k := k)
    obtain ⟨j, hj⟩ : ∃ j, Tr.rimLength k = j + 1 := ⟨Tr.rimLength k - 1, by omega⟩
    exact Tr.convexHull_subset_linkSet (Tr.step_mem (k := k) (i := j) (by omega))
      (subset_convexHull ℝ _ (by simp [hj]))
  · exact Tr.convexHull_subset_linkSet (Tr.step_mem hi) (subset_convexHull ℝ _ (by simp))

/-- A boundary edge is on the chain of one edge of the link. -/
theorem eq_of_mem_chainEdges {e : Finset E} (he : e ∈ chainEdges (Tr.rim k) (Tr.rimLength k))
    (he' : e ∈ chainEdges (Tr.rim k') (Tr.rimLength k')) : k = k' := by
  classical
  obtain ⟨i, hi, rfl⟩ := mem_image.1 he
  have hne := Tr.rim_ne (mem_range.1 hi)
  set bad : Finset E := (chainEdges (S.link k) (S.linkLength k) ∪
    chainEdges (S.link k') (S.linkLength k')).biUnion id
  obtain ⟨_, ⟨s, hs, rfl⟩, hbad⟩ := (((Set.Ioo_infinite (zero_lt_one' ℝ)).image
    (f := fun s : ℝ => Tr.rim k i + s • (Tr.rim k (i + 1) - Tr.rim k i))
    (((add_right_injective _).comp (smul_left_injective ℝ (sub_ne_zero.2 hne.symm))).injOn)).sdiff
      bad.finite_toSet).nonempty
  set m := Tr.rim k i + s • (Tr.rim k (i + 1) - Tr.rim k i)
  have hm := openFace_subset_convexHull _ (add_smul_mem_openFace_pair hne hs.1 hs.2)
  have key : ∀ {l}, ({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) ∈
      chainEdges (Tr.rim l) (Tr.rimLength l) → l = k ∨ l = k' →
      ∃ f ∈ chainEdges (S.link l) (S.linkLength l), m ∈ openFace f ∧
        ∃ τ ∈ S.triangles, f ⊆ τ := by
    intro l hl hlk
    obtain ⟨f, hf, hmf⟩ := Set.mem_iUnion₂.1 ((Tr.rim_space l).le (Set.mem_biUnion hl hm))
    obtain ⟨g, hgf, hg, hmg⟩ := exists_mem_openFace hmf
    obtain ⟨τ, hτ⟩ := card_pos.1 ((S.card_white_link l f hf).symm ▸ Nat.one_pos :
      0 < ((S.white (F.under l)).filter (f ⊆ ·)).card)
    refine ⟨f, hf, ?_, τ, (S.mem_triangles τ).2 (.inl ⟨_, (mem_filter.1 hτ).1⟩),
      (mem_filter.1 hτ).2⟩
    rcases eq_or_ne g f with rfl | hgne
    · exact hmg
    refine absurd ?_ hbad
    have hgcard : g.card ≤ 1 := by
      have h1 := card_lt_card (hgf.ssubset_of_ne hgne)
      obtain ⟨a, -, rfl⟩ := mem_image.1 hf
      have := card_le_two (a := S.link l a) (b := S.link l (a + 1))
      omega
    obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm hgcard hg.card_pos)
    rw [openFace_singleton, Set.mem_singleton_iff] at hmg
    refine mem_biUnion.2 ⟨f, ?_, show m ∈ f from (show v = m from hmg.symm) ▸
      hgf (mem_singleton_self v)⟩
    rcases hlk with rfl | rfl
    exacts [mem_union_left _ hf, mem_union_right _ hf]
  obtain ⟨f, hf, hmf, τ, hτ, hfτ⟩ := key he (.inl rfl)
  obtain ⟨f', hf', hmf', τ', hτ', hfτ'⟩ := key he' (.inr rfl)
  refine S.eq_of_mem_link k k' f hf ?_
  rwa [(S.isEmbedded.subset_of_mem_openFace hτ hτ' hfτ hfτ' hmf
    (openFace_subset_convexHull _ hmf')).antisymm (S.isEmbedded.subset_of_mem_openFace hτ' hτ hfτ'
      hfτ hmf' (openFace_subset_convexHull _ hmf))]

/-- An inner point of a chain is at one place of one chain. -/
theorem eq_of_rim_eq (hT : IsSurface T) (hi₀ : 0 < i) (hi : i < Tr.rimLength k)
    (hj : j ≤ Tr.rimLength k') (h : Tr.rim k i = Tr.rim k' j) : k = k' ∧ i = j := by
  obtain ⟨i, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  set x := Tr.rim k (i + 1) with hx
  set d₁ : Finset E := {Tr.rim k i, x}
  set d₂ : Finset E := {x, Tr.rim k (i + 2)}
  have hmem₁ : d₁ ∈ chainEdges (Tr.rim k) (Tr.rimLength k) := Tr.step_mem (by omega)
  have hmem₂ : d₂ ∈ chainEdges (Tr.rim k) (Tr.rimLength k) := Tr.step_mem hi
  have hb₁ : d₁ ∈ boundary T := (Tr.mem_boundary _).2 ⟨k, hmem₁⟩
  have hb₂ : d₂ ∈ boundary T := (Tr.mem_boundary _).2 ⟨k, hmem₂⟩
  have hne : d₁ ≠ d₂ := fun e => by
    have : Tr.rim k i ∈ d₂ := e ▸ mem_insert_self _ _
    simp only [d₂, hx, mem_insert, mem_singleton] at this
    rcases this with e | e <;>
      have := Tr.rim_injOn k (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e <;> omega
  have hpair : ({d₁, d₂} : Finset (Finset E)) = (boundary T).filter (x ∈ ·) :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, hb₁, hb₂, d₁, d₂])
      (by rw [hT.card_boundary_eq_two (mem_vertices.2 ⟨d₁, hb₁, by simp [d₁]⟩), card_pair hne])
  have hd : ∃ d ∈ chainEdges (Tr.rim k') (Tr.rimLength k'), x ∈ d := by
    have := Tr.rimLength_pos (k := k')
    rcases hj.eq_or_lt with rfl | hj
    · obtain ⟨a, ha⟩ : ∃ a, Tr.rimLength k' = a + 1 := ⟨Tr.rimLength k' - 1, by omega⟩
      exact ⟨_, Tr.step_mem (i := a) (by omega), by simp [h, ha]⟩
    · exact ⟨_, Tr.step_mem hj, by simp [h]⟩
  obtain ⟨d, hd, hxd⟩ := hd
  have hdmem : d ∈ ({d₁, d₂} : Finset (Finset E)) := by
    rw [hpair]
    exact mem_filter.2 ⟨(Tr.mem_boundary _).2 ⟨k', hd⟩, hxd⟩
  have hk : k = k' := by
    rcases mem_insert.1 hdmem with rfl | hdmem
    · exact Tr.eq_of_mem_chainEdges hmem₁ hd
    · rw [mem_singleton] at hdmem
      subst hdmem
      exact Tr.eq_of_mem_chainEdges hmem₂ hd
  subst hk
  exact ⟨rfl, Tr.rim_injOn k (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hj) h⟩

/-- The places of endpoints on one edge follow their numbers. -/
theorem endPlace_strictMono (k : C × Bool) :
    StrictMono fun i : Fin (M.numEnds k) => Tr.endPlace ⟨k, i⟩ := by
  intro a b hab
  have hlet : (a : ℕ) < M.numLetters k := by
    have := b.isLt
    have : (a : ℕ) < b := hab
    simp only [Marks.numLetters, Marks.listLength, Tr.band_eq, Bool.false_eq_true, if_false,
      zero_add]
    split_ifs <;> omega
  exact (Tr.endPlace_lt k a ⟨a, hlet⟩ le_rfl).trans (Tr.letterPlace_lt k b ⟨a, hlet⟩ hab)

/-- The places of letters on one edge follow their numbers. -/
theorem letterPlace_strictMono (k : C × Bool) :
    StrictMono fun i : Fin (M.numLetters k) => Tr.letterPlace ⟨k, i⟩ := by
  intro a b hab
  have hab : (a : ℕ) < b := hab
  have hend : (b : ℕ) < M.numEnds k := by
    have hb := b.isLt
    by_cases hn : M.numEnds k = 0 <;>
      simp [Marks.numLetters, Marks.listLength, Tr.band_eq, hn] at hb <;> omega
  exact (Tr.letterPlace_lt k ⟨b, hend⟩ a hab).trans (Tr.endPlace_lt k ⟨b, hend⟩ b le_rfl)

/-- An endpoint and a letter are at different places. -/
theorem endPlace_ne_letterPlace (k : C × Bool) (i : Fin (M.numEnds k))
    (j : Fin (M.numLetters k)) : Tr.endPlace ⟨k, i⟩ ≠ Tr.letterPlace ⟨k, j⟩ := by
  rcases le_or_gt (i : ℕ) j with h | h
  exacts [(Tr.endPlace_lt k i j h).ne, (Tr.letterPlace_lt k i j h).ne']

/-- The points of the endpoints and the letters are distinct. -/
theorem points_injective (Tr : S.Trace T M) (hT : IsSurface T) :
    Function.Injective (Sum.elim (fun p => Tr.rim p.1 (Tr.endPlace p))
      (fun l => Tr.rim l.1 (Tr.letterPlace l)) : M.Endpoint ⊕ M.Letter → E) := by
  rintro (⟨k, a⟩ | ⟨k, a⟩) (⟨k', b⟩ | ⟨k', b⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.endPlace_mem ⟨k, a⟩).1 (Tr.endPlace_mem ⟨k, a⟩).2
      (Tr.endPlace_mem ⟨k', b⟩).2.le h
    rw [(Tr.endPlace_strictMono k).injective hab]
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.endPlace_mem ⟨k, a⟩).1 (Tr.endPlace_mem ⟨k, a⟩).2
      (Tr.letterPlace_mem ⟨k', b⟩).2.le h
    exact absurd hab (Tr.endPlace_ne_letterPlace k a b)
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.letterPlace_mem ⟨k, a⟩).1
      (Tr.letterPlace_mem ⟨k, a⟩).2 (Tr.endPlace_mem ⟨k', b⟩).2.le h
    exact absurd hab.symm (Tr.endPlace_ne_letterPlace k b a)
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.letterPlace_mem ⟨k, a⟩).1
      (Tr.letterPlace_mem ⟨k, a⟩).2 (Tr.letterPlace_mem ⟨k', b⟩).2.le h
    rw [(Tr.letterPlace_strictMono k).injective hab]

end Trace

namespace IsCut

variable (h : S.IsCut T R) {x : E}

include h in
/-- A point of a chain is a vertex of the refinement. -/
theorem rim_mem_vertices (Tr : S.Trace T M) {k : C × Bool} {i : ℕ} (hi : i ≤ Tr.rimLength k) :
    Tr.rim k i ∈ vertices R := by
  refine h.refinement.vertices_subset (vertices_boundary_subset ?_)
  rcases hi.eq_or_lt with rfl | hi
  · have := Tr.rimLength_pos (k := k)
    obtain ⟨j, hj⟩ : ∃ j, Tr.rimLength k = j + 1 := ⟨Tr.rimLength k - 1, by omega⟩
    exact mem_vertices.2 ⟨_, (Tr.mem_boundary _).2 ⟨k, Tr.step_mem (i := j) (by omega)⟩,
      by simp [hj]⟩
  · exact mem_vertices.2 ⟨_, (Tr.mem_boundary _).2 ⟨k, Tr.step_mem hi⟩, by simp⟩

include h in
/-- A vertex on the link is on the boundary. -/
theorem mem_vertices_boundary (hx : x ∈ vertices R) (hlink : x ∈ S.linkSet) :
    x ∈ vertices (boundary R) := by
  rw [← h.boundary_space] at hlink
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 hlink
  obtain ⟨-, s, hs, hbs⟩ := mem_edges.1 (boundary_subset_edges hb)
  exact mem_vertices.2 ⟨b, hb, h.refinement.isEmbedded.mem_of_mem_face hs hbs hx hxb⟩

include h in
/-- Near a vertex every face that is met holds it. -/
theorem eventually_mem_face (hx : x ∈ vertices R) :
    ∀ᶠ m in 𝓝 x, ∀ s ∈ R, ∀ e ⊆ s, m ∈ convexHull ℝ (e : Set E) → x ∈ e :=
  h.refinement.isEmbedded.eventually_mem_face hx

include h in
/-- Along an edge of the graph off the boundary the surface is in the cells off the link, near
each of its ends. -/
theorem eventually_along {d : Finset E} (hd : d ∈ S.cutGraph R) (hb : d ∉ boundary R)
    (hxd : x ∈ d) {P : E → Prop}
    (hP : ∀ᶠ y in 𝓝 x, ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) → y ∈ S.space → P y) :
    ∃ q, d = {x, q} ∧ q ≠ x ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (q - x) ∈ openFace d ∧
      x + e • (q - x) ∉ S.linkSet ∧ P (x + e • (q - x)) := by
  obtain ⟨he, τ, hτ, hdτ⟩ := (mem_cutGraph.1 hd).resolve_left hb
  obtain ⟨he2, s, hs, hds⟩ := mem_edges.1 he
  obtain ⟨q, hq⟩ := card_eq_one.1 (by rw [card_erase_of_mem hxd, he2] : (d.erase x).card = 1)
  have hqd : q ∈ d.erase x := hq ▸ mem_singleton_self q
  have hdq : d = {x, q} := by rw [← insert_erase hxd, hq]
  refine ⟨q, hdq, (mem_erase.1 hqd).1, ?_⟩
  obtain ⟨t, ht, hst⟩ := h.refinement.exists_superset s hs
  filter_upwards [eventually_nhdsGT_add_smul hP (q - x), Ioo_mem_nhdsGT (zero_lt_one' ℝ)]
    with e heP he01
  have hmem : x + e • (q - x) ∈ openFace d :=
    hdq ▸ add_smul_mem_openFace_pair (mem_erase.1 hqd).1.symm he01.1 he01.2
  exact ⟨hmem, h.notMem_linkSet he hb hmem, heP t ht
    (hst (convexHull_mono (coe_subset.2 hds) (openFace_subset_convexHull _ hmem)))
    (Set.mem_biUnion hτ (convexHull_min hdτ (convex_convexHull ℝ _)
      (openFace_subset_convexHull _ hmem)))⟩

include h in
/-- At a plain point of the link the graph is the boundary, with two edges. -/
theorem card_plain (Tr : S.Trace T M) (hx : x ∈ vertices (S.cutGraph R)) (hlink : x ∈ S.linkSet)
    (hp : ∀ p, Tr.rim p.1 (Tr.endPlace p) ≠ x) (hl : ∀ l, Tr.rim l.1 (Tr.letterPlace l) ≠ x) :
    ((S.cutGraph R).filter (x ∈ ·)).card = 2 ∧
      ∀ d ∈ S.cutGraph R, x ∈ d → d ∈ boundary R := by
  have hall : ∀ d ∈ S.cutGraph R, x ∈ d → d ∈ boundary R := fun d hd hxd => by
    by_contra hb
    obtain ⟨q, -, -, hev⟩ := h.eventually_along hd hb hxd (Tr.plain x hlink hp hl)
    obtain ⟨e, -, h1, h2⟩ := hev.exists
    exact h1 h2
  refine ⟨?_, hall⟩
  obtain ⟨d, hd, hxd⟩ := mem_vertices.1 hx
  rw [show (S.cutGraph R).filter (x ∈ ·) = (boundary R).filter (x ∈ ·) by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨hall d h.1 h.2, h.2⟩, fun h => ⟨mem_cutGraph.2 (.inl h.1), h.2⟩⟩]
  exact h.refinement.isSurface.card_boundary_eq_two (mem_vertices.2 ⟨d, hall d hd hxd, hxd⟩)

include h in
/-- **A ray of the common part.** At a vertex on the link from which the common part leaves in
one ray into one of given cells, the graph has one edge off the boundary, in one of these. -/
theorem exists_ray_edge (hx : x ∈ vertices R) (hlink : x ∈ S.linkSet) {Z : Finset (Finset E)}
    (hZ : ∀ τ ∈ Z, τ ∈ S.triangles) {u : E}
    (hray : ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • u ∉ S.linkSet ∧
      (∃ t ∈ T, x + ε • u ∈ convexHull ℝ (t : Set E)) ∧
      ∃ τ ∈ Z, x + ε • u ∈ convexHull ℝ (τ : Set E))
    (honly : ∀ᶠ y in 𝓝 x, ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) → y ∈ S.space →
      y ∈ S.linkSet ∨ ∃ ε : ℝ, 0 < ε ∧ y = x + ε • u) :
    x ∈ vertices (boundary R) ∧ ((S.cutGraph R).filter (x ∈ ·)).card = 3 ∧
      ∃ d ∈ S.cutGraph R \ boundary R, (∃ τ ∈ Z, (d : Set E) ⊆ convexHull ℝ (τ : Set E)) ∧ x ∈ d ∧
        ∀ d' ∈ S.cutGraph R, x ∈ d' → d' ∉ boundary R → d' = d := by
  classical
  have hxb := h.mem_vertices_boundary hx hlink
  obtain ⟨ε, ⟨hm_link, ⟨t, ht, hmt⟩, τ, hτ, hmτ⟩, hnear⟩ :=
    (hray.and (eventually_nhdsGT_add_smul (h.eventually_mem_face hx) u)).exists
  obtain ⟨s, hs, hms⟩ := Set.mem_iUnion₂.1 (h.refinement.subset_space t ht hmt)
  obtain ⟨d, hds, -, hmd⟩ := exists_mem_openFace hms
  have hxd : x ∈ d := hnear s hs d hds (openFace_subset_convexHull _ hmd)
  have hdτ : (d : Set E) ⊆ convexHull ℝ (τ : Set E) :=
    h.subset_of_mem hs hds hmd (hZ τ hτ) subset_rfl hmτ
  have hd2 : d.card = 2 := by
    have hle := card_le_card hds
    rw [h.refinement.isEmbedded.card_eq s hs] at hle
    have h1 : d.card ≠ 1 := fun h1 => by
      obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      rw [openFace_singleton, Set.mem_singleton_iff] at hmd
      rw [hmd, ← mem_singleton.1 hxd] at hm_link
      exact hm_link hlink
    have h3 : d.card ≠ 3 := fun h3 => h.not_subset_convexHull hs (hZ τ hτ)
      (eq_of_subset_of_card_le hds (by rw [h3, h.refinement.isEmbedded.card_eq s hs]) ▸ hdτ)
    have := card_pos.2 ⟨x, hxd⟩
    omega
  have hdE : d ∈ edges R := mem_edges.2 ⟨hd2, s, hs, hds⟩
  have hdb : d ∉ boundary R := fun hb => hm_link (h.boundary_space ▸
    Set.mem_biUnion hb (openFace_subset_convexHull _ hmd))
  have hdG : d ∈ S.cutGraph R := mem_cutGraph.2 (.inr ⟨hdE, τ, hZ τ hτ, hdτ⟩)
  have hdir : ∀ d' ∈ S.cutGraph R, x ∈ d' → d' ∉ boundary R →
      ∃ c : ℝ, 0 < c ∧ x ≠ x + c • u ∧ d' = {x, x + c • u} := by
    intro d' hd' hxd' hb'
    obtain ⟨q, hq, hqx, hev⟩ := h.eventually_along hd' hb' hxd' honly
    obtain ⟨e, ⟨-, hel, he⟩, (he0 : 0 < e)⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, heq⟩ := he.resolve_left hel
    have hqu : q = x + (δ / e) • u := by
      refine smul_right_injective E he0.ne' ?_
      show e • q = e • (x + (δ / e) • u)
      rw [smul_add, smul_smul, mul_div_cancel₀ _ he0.ne']
      linear_combination (norm := module) heq
    exact ⟨δ / e, div_pos hδ he0, hqu ▸ hqx.symm, hqu ▸ hq⟩
  have huniq : ∀ d' ∈ S.cutGraph R, x ∈ d' → d' ∉ boundary R → d' = d := by
    intro d' hd' hxd' hb'
    obtain ⟨c, hc, hne, hcd⟩ := hdir d' hd' hxd' hb'
    obtain ⟨c₀, hc₀, hne₀, hcd₀⟩ := hdir d hdG hxd hdb
    have hmem : ∀ {c : ℝ}, 0 < c → x ≠ x + c • u → ∀ᶠ e in 𝓝[>] (0 : ℝ),
        x + e • u ∈ openFace ({x, x + c • u} : Finset E) := fun {c} hc hne => by
      filter_upwards [Ioo_mem_nhdsGT hc] with e he
      convert add_smul_mem_openFace_pair hne (α := e / c) (div_pos he.1 hc)
        ((div_lt_one hc).2 he.2) using 1
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']
    obtain ⟨e, he, he₀⟩ := ((hmem hc hne).and (hmem hc₀ hne₀)).exists
    rw [← hcd] at he
    rw [← hcd₀] at he₀
    obtain ⟨w, hw, hw₁, hwe⟩ := he
    exact h.refinement.isEmbedded.edge_eq_of_mem_openFace ((mem_cutGraph.1 hd').resolve_left hb').1
      hdE hw hw₁ (hwe ▸ openFace_subset_convexHull _ he₀)
  refine ⟨hxb, ?_, d, mem_sdiff.2 ⟨hdG, hdb⟩, ⟨τ, hτ, hdτ⟩, hxd, huniq⟩
  rw [show (S.cutGraph R).filter (x ∈ ·) = insert d ((boundary R).filter (x ∈ ·)) by
    ext d'
    simp only [mem_filter, mem_insert]
    refine ⟨fun hd' => ?_, ?_⟩
    · by_cases hb : d' ∈ boundary R
      exacts [.inr ⟨hb, hd'.2⟩, .inl (huniq d' hd'.1 hd'.2 hb)]
    · rintro (rfl | hd')
      exacts [⟨hdG, hxd⟩, ⟨mem_cutGraph.2 (.inl hd'.1), hd'.2⟩]]
  rw [card_insert_of_notMem (fun hd => hdb (mem_filter.1 hd).1),
    h.refinement.isSurface.card_boundary_eq_two hxb]

include h in
/-- **An endpoint.** The graph has two boundary edges and one edge into the white face. -/
theorem card_end (Tr : S.Trace T M) (p : M.Endpoint) :
    Tr.rim p.1 (Tr.endPlace p) ∈ vertices (boundary R) ∧
      ((S.cutGraph R).filter (Tr.rim p.1 (Tr.endPlace p) ∈ ·)).card = 3 ∧
      ∃ d ∈ S.whiteEdges R (F.under p.1), Tr.rim p.1 (Tr.endPlace p) ∈ d ∧
        ∀ d' ∈ S.cutGraph R, Tr.rim p.1 (Tr.endPlace p) ∈ d' → d' ∉ boundary R → d' = d := by
  classical
  obtain ⟨u, hray, honly⟩ := Tr.end_ray p
  obtain ⟨h1, h2, d, hd, hdZ, hxd, huniq⟩ := h.exists_ray_edge
    (h.rim_mem_vertices Tr (Tr.endPlace_mem p).2.le) (Tr.rim_mem_linkSet (Tr.endPlace_mem p).2.le)
    (Z := S.white (F.under p.1)) (fun τ hτ => (S.mem_triangles τ).2 (.inl ⟨_, hτ⟩)) hray honly
  exact ⟨h1, h2, d, mem_filter.2 ⟨hd, hdZ⟩, hxd, huniq⟩

include h in
/-- **A letter.** The graph has two boundary edges and one edge into the black face. -/
theorem card_letter (Tr : S.Trace T M) (l : M.Letter) :
    Tr.rim l.1 (Tr.letterPlace l) ∈ vertices (boundary R) ∧
      ((S.cutGraph R).filter (Tr.rim l.1 (Tr.letterPlace l) ∈ ·)).card = 3 ∧
      ∃ d ∈ S.blackEdges R l.1, Tr.rim l.1 (Tr.letterPlace l) ∈ d ∧
        ∀ d' ∈ S.cutGraph R, Tr.rim l.1 (Tr.letterPlace l) ∈ d' → d' ∉ boundary R → d' = d := by
  classical
  obtain ⟨u, hray, honly⟩ := Tr.letter_ray l
  obtain ⟨h1, h2, d, hd, hdZ, hxd, huniq⟩ := h.exists_ray_edge
    (h.rim_mem_vertices Tr (Tr.letterPlace_mem l).2.le)
    (Tr.rim_mem_linkSet (Tr.letterPlace_mem l).2.le)
    (Z := S.black l.1) (fun τ hτ => (S.mem_triangles τ).2 (.inr ⟨_, hτ⟩)) hray honly
  exact ⟨h1, h2, d, mem_filter.2 ⟨hd, hdZ⟩, hxd, huniq⟩

end IsCut

end Canon.Flyping.FrameCells

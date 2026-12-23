/-
Two encodings of Jacobi diagrams: readings.
-/
import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Readings of Jacobi diagrams

The library has two encodings of the Jacobi diagrams on a skeleton with labels.  A `JacobiDiagram`
names its half-edges by numbers, and a `Jacobi.ListedDiagram` has finite types of vertices and, for
each component of the skeleton and each label, a list of legs.  A reading compares the two: it
places the half-edges of the second at those of the first, so that the edges, the cyclic orders at
the trivalent vertices and the order of the legs on the skeleton agree.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

variable {X : TangleSkeleton} {Y : Type}

/-- The sites of the legs of a diagram on the skeleton `X` with labels in `Y`: the circles and arcs
of the skeleton, and the labels. -/
abbrev Site (X : TangleSkeleton) (Y : Type) : Type := (Fin X.circles ⊕ Fin X.arcs) ⊕ Y

/-- The kinds of the sites. -/
abbrev kind (X : TangleSkeleton) (Y : Type) : Site X Y → SiteKind :=
  BasedSpace.basedKinds Sum.isLeft Y

/-- The half-edge that ends at the point number `t` of a site. -/
def point : Site X Y → ℕ → JacobiDiagram.HalfEdge X Y
  | .inl j, t => .foot j t
  | .inr y, n => .leg y n

/-- The half-edges at two points agree exactly when the sites and the numbers agree. -/
theorem point_inj {s s' : Site X Y} {t t' : ℕ} :
    point s t = point s' t' ↔ s = s' ∧ t = t' := by
  rcases s with j | y <;> rcases s' with j' | y' <;> simp [point]

/-- The half-edge at a point of a site is not at a trivalent vertex. -/
@[simp]
theorem isInner_point (s : Site X Y) (t : ℕ) : (point s t).isInner = false := by
  rcases s with j | y <;> rfl

/-- The half-edge at a point of a site differs from each half-edge at a trivalent vertex. -/
theorem point_ne_inner (s : Site X Y) (t v : ℕ) (k : Fin 3) :
    point s t ≠ JacobiDiagram.HalfEdge.inner v k := by
  rcases s with j | y <;> simp [point]

/-- A half-edge is at a trivalent vertex or at a point of a site. -/
theorem exists_eq_inner_or_point (e : JacobiDiagram.HalfEdge X Y) :
    (∃ n k, e = .inner n k) ∨ ∃ s t, e = point s t := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact .inl ⟨v, k, rfl⟩
  · exact .inr ⟨.inr y, n, rfl⟩
  · exact .inr ⟨.inl j, t, rfl⟩

/-- A placement of the half-edges of a diagram: those at a trivalent vertex go to a vertex, in the
same cyclic order, and the legs at a site go to points of this site, in the same order on an arc and
in the same cyclic order on a circle. -/
structure IsPlacement (E : ListedDiagram (Site X Y))
    (f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y) : Prop where
  injective : Function.Injective f
  vertex : ∀ v, ∃ n r, ∀ i, f (.inl (v, i)) = .inner n (i + r)
  leg : ∀ s, ∃ (t : E.L → ℕ) (l : List E.L), (kind X Y s).SameLegs l (E.legs s) ∧
    (∀ a ∈ l, f (.inr a) = point s (t a)) ∧ (l.map t).Pairwise (· < ·)

/-- A straight placement keeps the numbers of the slots at the vertices and the order of all lists
of legs. -/
structure IsStraight (E : ListedDiagram (Site X Y))
    (f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y) : Prop where
  injective : Function.Injective f
  vertex : ∀ v, ∃ n, ∀ i, f (.inl (v, i)) = .inner n i
  leg : ∀ s, ∃ t : E.L → ℕ, (∀ a ∈ E.legs s, f (.inr a) = point s (t a)) ∧
    ((E.legs s).map t).Pairwise (· < ·)

/-- A reading of a diagram with numbered half-edges: the images of the half-edges of the other
diagram are the half-edges in use, and the edges agree. -/
structure IsReading (D : JacobiDiagram X Y) (E : ListedDiagram (Site X Y))
    (f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y) : Prop where
  mem_ends : ∀ e, e ∈ D.ends ↔ ∃ h, f h = e
  pair : ∀ h, D.pair (f h) = f (E.graph.pair h)

/-- The diagram `D` is a reading of the diagram `E` for some placement. -/
def Reads (D : JacobiDiagram X Y) (E : ListedDiagram (Site X Y)) : Prop :=
  ∃ f, IsPlacement E f ∧ IsReading D E f

/-- A straight placement is a placement. -/
theorem IsStraight.isPlacement {E : ListedDiagram (Site X Y)}
    {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y} (hf : IsStraight E f) :
    IsPlacement E f where
  injective := hf.injective
  vertex v := (hf.vertex v).imp fun n hn => ⟨0, by simpa using hn⟩
  leg s := (hf.leg s).imp fun t ht => ⟨E.legs s, SiteKind.SameLegs.refl _ _, ht⟩

namespace IsPlacement

variable {E : ListedDiagram (Site X Y)}
  {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}

/-- A leg goes to a point of its site. -/
theorem exists_leg (hf : IsPlacement E f) {s : Site X Y} {a : E.L} (ha : a ∈ E.legs s) :
    ∃ t, f (.inr a) = point s t := by
  obtain ⟨t, l, hl, ht, -⟩ := hf.leg s
  exact ⟨t a, ht a (hl.perm.mem_iff.2 ha)⟩

open Classical in
/-- Every placement of the half-edges of a diagram is a reading of exactly one diagram with numbered
half-edges. -/
theorem existsUnique_isReading (hf : IsPlacement E f) : ∃! D, IsReading D E f := by
  refine ⟨{
    ends := Finset.univ.image f
    pair := E.graph.pair.viaEmbedding ⟨f, hf.injective⟩
    pair_pair := fun e => ?_
    pair_eq_self := fun e => ?_
    inner_mem := fun v k k' h => ?_ }, ⟨fun e => ?_, fun h => ?_⟩, fun D hD => ?_⟩
  · by_cases he : e ∈ Set.range (⟨f, hf.injective⟩ : _ ↪ JacobiDiagram.HalfEdge X Y)
    · obtain ⟨h, rfl⟩ := he
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, E.graph.pair_pair]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
  · by_cases he : e ∈ Set.range (⟨f, hf.injective⟩ : _ ↪ JacobiDiagram.HalfEdge X Y)
    · obtain ⟨h, rfl⟩ := he
      rw [Equiv.Perm.viaEmbedding_apply]
      simpa [hf.injective.eq_iff] using E.graph.pair_ne h
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
      simpa using he
  · obtain ⟨h, -, hh⟩ := Finset.mem_image.1 h
    rcases h with ⟨w, i⟩ | l
    · obtain ⟨n, r, hn⟩ := hf.vertex w
      rw [hn] at hh
      obtain ⟨rfl, rfl⟩ := JacobiDiagram.HalfEdge.inner.inj hh
      exact Finset.mem_image.2 ⟨.inl (w, k' - r), Finset.mem_univ _, by rw [hn, sub_add_cancel]⟩
    · obtain ⟨s, hs⟩ := E.legs_cover l
      obtain ⟨t, hl⟩ := hf.exists_leg hs
      exact absurd (hl.symm.trans hh) (point_ne_inner _ _ _ _)
  · simp
  · exact Equiv.Perm.viaEmbedding_apply _ ⟨f, hf.injective⟩ h
  · have hends : D.ends = Finset.univ.image f := Finset.ext fun e => by
      rw [hD.mem_ends]
      simp
    refine JacobiDiagram.ext hends (funext fun e => ?_)
    by_cases he : e ∈ Set.range (⟨f, hf.injective⟩ : _ ↪ JacobiDiagram.HalfEdge X Y)
    · obtain ⟨h, rfl⟩ := he
      exact (hD.pair h).trans (Equiv.Perm.viaEmbedding_apply _ ⟨f, hf.injective⟩ h).symm
    · change _ = Equiv.Perm.viaEmbedding _ _ _
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he, D.pair_eq_self, hD.mem_ends]
      exact he

end IsPlacement

/-- The half-edges of every diagram have a straight placement. -/
theorem exists_isStraight (E : ListedDiagram (Site X Y)) : ∃ f, IsStraight E f := by
  classical
  choose site hsite using E.legs_cover
  have hs : ∀ {s a}, a ∈ E.legs s → site a = s := fun {s a} ha =>
    by_contra fun h => E.legs_disjoint _ _ h (hsite a) ha
  refine ⟨Sum.elim (fun p => .inner (Fintype.equivFin E.V p.1) p.2) fun a =>
    point (site a) ((E.legs (site a)).idxOf a), ?_,
    fun v => ⟨Fintype.equivFin E.V v, fun i => rfl⟩, fun s =>
    ⟨fun a => (E.legs s).idxOf a, fun a ha => by rw [Sum.elim_inr, hs ha], ?_⟩⟩
  · rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) h
    · simp only [Sum.elim_inl, JacobiDiagram.HalfEdge.inner.injEq, Fin.val_inj,
        EmbeddingLike.apply_eq_iff_eq] at h
      rw [h.1, h.2]
    · exact absurd h.symm (point_ne_inner _ _ _ _)
    · exact absurd h (point_ne_inner _ _ _ _)
    · obtain ⟨h1, h2⟩ := point_inj.1 h
      rw [← h1] at h2
      rw [(List.idxOf_inj (hsite a)).1 h2]
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rwa [(E.legs_nodup s).idxOf_getElem, (E.legs_nodup s).idxOf_getElem]

/-- The partner of a half-edge in use is in use. -/
theorem pair_mem_ends (D : JacobiDiagram X Y) {e : JacobiDiagram.HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra h
  rw [← D.pair_eq_self, D.pair_pair] at h
  exact (D.pair_eq_self e).1 h.symm he

/-- Every diagram with numbered half-edges has a straight reading. -/
theorem exists_isReading (D : JacobiDiagram X Y) : ∃ E f, IsStraight E f ∧ IsReading D E f := by
  classical
  let V := {n : ℕ // JacobiDiagram.HalfEdge.inner n 0 ∈ D.ends}
  let L := {p : Site X Y × ℕ // point p.1 p.2 ∈ D.ends}
  let f : Jacobi.HalfEdge V L → D.ends := Sum.elim
    (fun p => ⟨.inner p.1 p.2, D.inner_mem _ _ _ p.1.2⟩) fun p => ⟨point p.1.1 p.1.2, p.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨e, he⟩ => ?_⟩
    · rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) h
      · obtain ⟨h1, h2⟩ := JacobiDiagram.HalfEdge.inner.inj (Subtype.ext_iff.1 h)
        exact congrArg Sum.inl (Prod.ext (Subtype.ext h1) h2)
      · exact absurd (Subtype.ext_iff.1 h).symm (point_ne_inner _ _ _ _)
      · exact absurd (Subtype.ext_iff.1 h) (point_ne_inner _ _ _ _)
      · obtain ⟨h1, h2⟩ := point_inj.1 (Subtype.ext_iff.1 h)
        exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 h2))
    · obtain ⟨n, k, rfl⟩ | ⟨s, t, rfl⟩ := exists_eq_inner_or_point e
      · exact ⟨.inl (⟨n, D.inner_mem _ _ _ he⟩, k), rfl⟩
      · exact ⟨.inr ⟨(s, t), he⟩, rfl⟩
  let g := Equiv.ofBijective f hf
  have : Finite (Jacobi.HalfEdge V L) := .of_equiv _ g.symm
  have : Fintype V := @Fintype.ofFinite _ <| .of_injective (fun v : V =>
    (.inl (v, 0) : Jacobi.HalfEdge V L)) fun v w h => by simpa using h
  have : Fintype L := @Fintype.ofFinite _ <| .of_injective (fun v : L =>
    (.inr v : Jacobi.HalfEdge V L)) Sum.inr_injective
  let ν : D.ends → D.ends := fun e => ⟨D.pair e, pair_mem_ends D e.2⟩
  have hν : Function.Involutive ν := fun e => Subtype.ext (D.pair_pair e)
  have hs : ∀ s : Site X Y, {t | point s t ∈ D.ends}.Finite := fun s =>
    D.ends.finite_toSet.preimage (fun t _ t' _ h => (point_inj.1 h).2)
  have hm : ∀ s, ∀ t ∈ (hs s).toFinset.sort, point s t ∈ D.ends := fun s t ht => by simpa using ht
  refine ⟨.mk V L ⟨(g.trans hν.toPerm).trans g.symm, fun x => ?_, fun x h => ?_⟩
    (fun s => (hs s).toFinset.sort.pmap (fun t ht => ⟨(s, t), ht⟩) (hm s)) ?_ ?_ ?_,
    fun h => f h, ⟨Subtype.val_injective.comp hf.1, fun v => ⟨v.1, fun i => rfl⟩,
    fun s => ⟨fun a => a.1.2, fun a ha => ?_, ?_⟩⟩, ⟨fun e => ?_, fun h => ?_⟩⟩
  · simp [hν.coe_toPerm, hν (g x)]
  · rw [Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.trans_apply, hν.coe_toPerm] at h
    exact (D.pair_eq_self _).1 (Subtype.ext_iff.1 h) (g x).2
  · exact fun s => .pmap (fun t _ t' _ h => congrArg (fun p : L => p.1.2) h)
      (Finset.sort_nodup _ _)
  · intro s s' hss a ha hb
    obtain ⟨t, ht, rfl⟩ := List.mem_pmap.1 ha
    obtain ⟨t', ht', h⟩ := List.mem_pmap.1 hb
    exact hss (congrArg (fun p : L => p.1.1) h).symm
  · rintro ⟨⟨s, t⟩, ht⟩
    exact ⟨s, List.mem_pmap.2 ⟨t, by simpa using ht, rfl⟩⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_pmap.1 ha
    rfl
  · change (List.map (fun a : L => a.1.2) (List.pmap _ _ _)).Pairwise _
    rw [List.map_pmap, List.pmap_eq_map, List.map_id']
    exact Finset.sortedLT_sort _ |>.pairwise
  · exact ⟨fun he => (hf.2 ⟨e, he⟩).imp fun _ h => congrArg Subtype.val h, fun ⟨h, hh⟩ =>
      hh ▸ (f h).2⟩
  · exact congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply f hf (ν (f h))).symm

end SharedLemmasB.JacobiReading

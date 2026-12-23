/-
Triangulations with a link in their edges and free vertices off it.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners

/-!
# Triangulations with a link and free vertices

The intermediate stages of the proof that H-moves connect H-triangulations are quasi-regular
triangulations with a set of edges forming a link that need not pass through every vertex. A
vertex off the link is free; without free vertices this is an H-triangulation.

## Main definitions

* `SpineCalculus.LinkedTriangulation M`: a quasi-regular triangulation with a link in its edges.
* `SpineCalculus.LinkedTriangulation.carrier`: the points of the link.
* `SpineCalculus.LinkedTriangulation.IsFree`: the free vertices, as points.
* `SpineCalculus.LinkedTriangulation.level`: their number.
* `SpineCalculus.LinkedTriangulation.toHTriangulation`,
  `SpineCalculus.LinkedTriangulation.ofHTriangulation`:
  the correspondence at level zero.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A point of a tetrahedron with the same image as a corner is a corner. -/
theorem exists_eq_single_of_tetrahedronMap_eq (hT : T.IsQuasiRegular) {t u : T.Tet} {a : Fin 4}
    {y : TuraevViro.truncatedTetrahedron (T.ideal u)}
    (h : T.tetrahedronMap u y = cornerPoint hT t a) :
    ∃ b, (y : Fin 4 → ℝ) = Pi.single b 1 := by
  have hS : ∀ p q : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t),
      GlueStep T.side T.perm T.ideal p q →
        ((∃ b, (p.2 : Fin 4 → ℝ) = Pi.single b 1) ↔ ∃ b, (q.2 : Fin 4 → ℝ) = Pi.single b 1) := by
    rintro p q ⟨f, -, -, -, hq⟩
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨T.perm f b, funext fun c => ?_⟩
      rw [hq, Function.comp_apply, hb]
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    · rintro ⟨b, hb⟩
      refine ⟨(T.perm f).symm b, funext fun c => ?_⟩
      have := congrFun hq (T.perm f c)
      rw [hb, Function.comp_apply, Equiv.symm_apply_apply] at this
      rw [← this]
      simp [Pi.single_apply, Equiv.eq_symm_apply]
  exact (QuotInvariant.iff_of_mk_eq hS (a := ⟨u, y⟩)
    (b := ⟨t, simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ a⟩⟩) (T.homeo.injective h)).2 ⟨a, rfl⟩

/-- A corner lies on an edge exactly when it is one of its ends. -/
theorem cornerPoint_mem_edgeSet_iff (hT : T.IsQuasiRegular) (t : T.Tet) (a : Fin 4) (e : T.Edge) :
    cornerPoint hT t a ∈ T.edgeSet e ↔ cornerPoint hT t a ∈ edgeEnds hT e := by
  constructor
  · rintro ⟨u, s, x, rfl, hx, hp⟩
    obtain ⟨b, hb⟩ := exists_eq_single_of_tetrahedronMap_eq hT hp
    have hbs : b ∈ s.1 := by
      by_contra h
      simpa [hb] using hx b h
    have hpb : cornerPoint hT t a = cornerPoint hT u b :=
      hp.symm.trans (congrArg (T.tetrahedronMap u) (Subtype.ext hb))
    obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 s.2
    have he : T.edge u s = edgeOf T u i j := by
      rw [edgeOf_eq hij]
      exact congrArg (T.edge u) (Subtype.ext hs)
    rw [he, edgeEnds_edgeOf hT hij, hpb, Sym2.mem_iff]
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hbs
    rcases hbs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    obtain ⟨u, i, j, hij, rfl⟩ := exists_edgeOf_eq e
    rw [edgeEnds_edgeOf hT hij, Sym2.mem_iff] at h
    rw [edgeOf_eq hij]
    rcases h with h | h <;> rw [h]
    · exact ⟨u, _, _, rfl, fun c hc => Pi.single_eq_of_ne (fun hci => hc (by simp [hci])) _, rfl⟩
    · exact ⟨u, _, _, rfl, fun c hc => Pi.single_eq_of_ne (fun hcj => hc (by simp [hcj])) _, rfl⟩

/-- A quasi-regular triangulation of `M` with a non-empty set of its edges, the link, such that
every vertex is an end of two or of none of them. -/
structure LinkedTriangulation (M : Type*) [TopologicalSpace M] where
  /-- The triangulation. -/
  tri : GluedTetrahedra M
  /-- It is quasi-regular. -/
  quasiRegular : tri.IsQuasiRegular
  /-- The edges of the link. -/
  linkEdges : Set tri.Edge
  /-- Every vertex is an end of two edges of the link or of none. -/
  ncard_ends : ∀ t a,
    {e ∈ linkEdges | cornerPoint quasiRegular t a ∈ edgeEnds quasiRegular e}.ncard = 2 ∨
    {e ∈ linkEdges | cornerPoint quasiRegular t a ∈ edgeEnds quasiRegular e}.ncard = 0
  /-- The link is not empty. -/
  nonempty : linkEdges.Nonempty

namespace LinkedTriangulation

variable (X : LinkedTriangulation M)

/-- The points of the link. -/
def carrier : Set M :=
  ⋃ e ∈ X.linkEdges, X.tri.edgeSet e

/-- A vertex of the triangulation, as a point, that is no end of an edge of the link. -/
def IsFree (p : M) : Prop :=
  (∃ t a, cornerPoint X.quasiRegular t a = p) ∧
    ∀ e ∈ X.linkEdges, p ∉ edgeEnds X.quasiRegular e

/-- The free vertices are finite in number. -/
theorem finite_setOf_isFree : {p | X.IsFree p}.Finite :=
  (Set.finite_range fun s : X.tri.Tet × Fin 4 => cornerPoint X.quasiRegular s.1 s.2).subset
    fun _ ⟨⟨t, a, h⟩, _⟩ => ⟨(t, a), h⟩

/-- The number of free vertices. -/
def level : ℕ :=
  {p | X.IsFree p}.ncard

/-- The level is zero exactly when every vertex is on the link. -/
theorem level_eq_zero_iff : X.level = 0 ↔ ∀ p, ¬ X.IsFree p := by
  rw [level, Set.ncard_eq_zero X.finite_setOf_isFree, Set.eq_empty_iff_forall_notMem]
  rfl

/-- A corner is free or the end of exactly two edges of the link. -/
theorem isFree_or_ncard_eq_two (t : X.tri.Tet) (a : Fin 4) :
    X.IsFree (cornerPoint X.quasiRegular t a) ∨
      {e ∈ X.linkEdges | cornerPoint X.quasiRegular t a ∈ edgeEnds X.quasiRegular e}.ncard = 2 := by
  rcases X.ncard_ends t a with h | h
  · exact Or.inr h
  · refine Or.inl ⟨⟨t, a, rfl⟩, fun e he hp => ?_⟩
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h
    exact Set.eq_empty_iff_forall_notMem.1 h e ⟨he, hp⟩

/-- The link of a linked triangulation is not empty. -/
theorem carrier_nonempty : X.carrier.Nonempty := by
  obtain ⟨e, he⟩ := X.nonempty
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  refine ⟨cornerPoint X.quasiRegular t a, Set.mem_biUnion he ?_⟩
  rw [cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hab]
  exact Sym2.mem_mk_left _ _

/-- Without free vertices a linked triangulation is an H-triangulation of its link. -/
def toHTriangulation (h : X.level = 0) : HTriangulation M X.carrier where
  tri := X.tri
  quasiRegular := X.quasiRegular
  linkEdges := X.linkEdges
  two_edges t a x hx := by
    have hp : X.tri.tetrahedronMap t x = cornerPoint X.quasiRegular t a :=
      congrArg (X.tri.tetrahedronMap t) (Subtype.ext hx)
    simp only [hp, cornerPoint_mem_edgeSet_iff]
    exact (X.isFree_or_ncard_eq_two t a).resolve_left (X.level_eq_zero_iff.1 h _)
  union_edges := rfl

variable {L : Set M}

/-- An H-triangulation of a non-empty link as a linked triangulation. -/
def ofHTriangulation (H : HTriangulation M L) (hL : L.Nonempty) : LinkedTriangulation M where
  tri := H.tri
  quasiRegular := H.quasiRegular
  linkEdges := H.linkEdges
  ncard_ends t a := by
    refine Or.inl ?_
    simp only [← cornerPoint_mem_edgeSet_iff]
    exact H.two_edges t a _ rfl
  nonempty := by
    obtain ⟨p, hp⟩ := hL
    rw [← H.union_edges] at hp
    obtain ⟨e, he, -⟩ := Set.mem_iUnion₂.1 hp
    exact ⟨e, he⟩

/-- The link of the linked triangulation of an H-triangulation is its link. -/
theorem carrier_ofHTriangulation (H : HTriangulation M L) (hL : L.Nonempty) :
    (ofHTriangulation H hL).carrier = L :=
  H.union_edges

/-- An H-triangulation has no free vertex. -/
theorem level_ofHTriangulation (H : HTriangulation M L) (hL : L.Nonempty) :
    (ofHTriangulation H hL).level = 0 := by
  refine (level_eq_zero_iff _).2 ?_
  rintro p ⟨⟨t, a, rfl⟩, h⟩
  have h2 := H.two_edges t a (simplexPoint H.quasiRegular t ⟨_, single_mem_stdSimplex ℝ a⟩) rfl
  obtain ⟨e, he, hp⟩ :
      {e ∈ H.linkEdges | cornerPoint H.quasiRegular t a ∈ H.tri.edgeSet e}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero fun h0 => absurd (h2.symm.trans h0) (by decide)
  exact h e he ((cornerPoint_mem_edgeSet_iff _ t a e).1 hp)

end LinkedTriangulation

end SpineCalculus

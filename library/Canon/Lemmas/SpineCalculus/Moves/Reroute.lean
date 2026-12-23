/-
Rerouting the link through a free vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation

/-!
# Rerouting the link through a free vertex

A free vertex `v` is touched where a face `v a b` has its edge `a b` in the link. Rerouting
replaces this edge by the two other edges of the face. The triangulation does not change, `v` is
no longer free and every other vertex keeps its number of link edges, so the level drops by one.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Touch`: a face with a free vertex and a link edge.
* `SpineCalculus.LinkedTriangulation.Touch.reroute`: the rerouted linked triangulation.

## Main results

* `SpineCalculus.LinkedTriangulation.Touch.isFree_reroute_iff`: the free vertices afterwards.
* `SpineCalculus.LinkedTriangulation.Touch.level_reroute`: the level drops by one.
* `SpineCalculus.LinkedTriangulation.Touch.reroute_eq`: the result depends only on the edges.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

namespace LinkedTriangulation

/-- Two linked triangulations with one triangulation and the same link edges are equal. -/
theorem eq_of_linkEdges {X Y : LinkedTriangulation M} (h : X.tri = Y.tri)
    (hL : HEq X.linkEdges Y.linkEdges) : X = Y := by
  cases X
  cases Y
  obtain rfl := h
  obtain rfl := eq_of_heq hL
  rfl

variable (X : LinkedTriangulation M)

/-- A face of a tetrahedron with a free vertex `mid` and its edge from `fst` to `snd` in the
link. -/
structure Touch where
  /-- A tetrahedron at the face. -/
  tet : X.tri.Tet
  /-- One end of the link edge. -/
  fst : Fin 4
  /-- The free vertex. -/
  mid : Fin 4
  /-- The other end of the link edge. -/
  snd : Fin 4
  fst_ne_mid : fst ≠ mid
  snd_ne_mid : snd ≠ mid
  fst_ne_snd : fst ≠ snd
  /-- The middle vertex is free. -/
  free : X.IsFree (cornerPoint X.quasiRegular tet mid)
  /-- The edge between the two others is in the link. -/
  mem : edgeOf X.tri tet fst snd ∈ X.linkEdges

namespace Touch

variable {X} (c : X.Touch)

/-- The point of the free vertex of a touch. -/
def point : M :=
  cornerPoint X.quasiRegular c.tet c.mid

/-- The edge of the link at a touch. -/
def oldEdge : X.tri.Edge :=
  edgeOf X.tri c.tet c.fst c.snd

/-- The edge from the first end to the free vertex. -/
def fstEdge : X.tri.Edge :=
  edgeOf X.tri c.tet c.fst c.mid

/-- The edge from the free vertex to the second end. -/
def sndEdge : X.tri.Edge :=
  edgeOf X.tri c.tet c.mid c.snd

/-- The link edges after rerouting. -/
def newEdges : Set X.tri.Edge :=
  insert c.fstEdge (insert c.sndEdge (X.linkEdges \ {c.oldEdge}))

/-- The same face with the ends of the link edge exchanged. -/
def swap : X.Touch where
  tet := c.tet
  fst := c.snd
  mid := c.mid
  snd := c.fst
  fst_ne_mid := c.snd_ne_mid
  snd_ne_mid := c.fst_ne_mid
  fst_ne_snd := c.fst_ne_snd.symm
  free := c.free
  mem := edgeOf_swap c.tet c.fst c.snd ▸ c.mem

/-- Exchanging the ends gives the same link edges. -/
theorem newEdges_swap : c.swap.newEdges = c.newEdges := by
  simp only [newEdges, oldEdge, fstEdge, sndEdge, swap, edgeOf_swap c.tet c.mid c.snd,
    edgeOf_swap c.tet c.fst c.mid, edgeOf_swap c.tet c.fst c.snd]
  exact Set.insert_comm _ _ _

/-- The ends of the edge of the link. -/
theorem ends_oldEdge : edgeEnds X.quasiRegular c.oldEdge =
    s(cornerPoint X.quasiRegular c.tet c.fst, cornerPoint X.quasiRegular c.tet c.snd) :=
  edgeEnds_edgeOf _ c.fst_ne_snd

/-- The ends of the first new edge. -/
theorem ends_fstEdge : edgeEnds X.quasiRegular c.fstEdge =
    s(cornerPoint X.quasiRegular c.tet c.fst, c.point) :=
  edgeEnds_edgeOf _ c.fst_ne_mid

/-- The ends of the second new edge. -/
theorem ends_sndEdge : edgeEnds X.quasiRegular c.sndEdge =
    s(c.point, cornerPoint X.quasiRegular c.tet c.snd) :=
  edgeEnds_edgeOf _ c.snd_ne_mid.symm

/-- The free vertex is an end of the first new edge. -/
theorem point_mem_fstEdge : c.point ∈ edgeEnds X.quasiRegular c.fstEdge := by
  rw [c.ends_fstEdge]
  exact Sym2.mem_mk_right _ _

/-- The free vertex is an end of the second new edge. -/
theorem point_mem_sndEdge : c.point ∈ edgeEnds X.quasiRegular c.sndEdge := by
  rw [c.ends_sndEdge]
  exact Sym2.mem_mk_left _ _

/-- The new edges are not in the old link. -/
theorem fstEdge_notMem : c.fstEdge ∉ X.linkEdges := fun h => c.free.2 _ h c.point_mem_fstEdge

/-- The second new edge is not in the old link. -/
theorem sndEdge_notMem : c.sndEdge ∉ X.linkEdges := fun h => c.free.2 _ h c.point_mem_sndEdge

/-- The two new edges differ. -/
theorem fstEdge_ne_sndEdge : c.fstEdge ≠ c.sndEdge := fun h => by
  have h' := congrArg (edgeEnds X.quasiRegular) h
  rw [c.ends_fstEdge, c.ends_sndEdge, Sym2.eq_swap, Sym2.congr_right] at h'
  exact c.fst_ne_snd (cornerPoint_injective X.quasiRegular c.tet h')

/-- The free vertex is an end of exactly two new link edges. -/
theorem ncard_point :
    {e ∈ c.newEdges | c.point ∈ edgeEnds X.quasiRegular e}.ncard = 2 := by
  have h : {e ∈ c.newEdges | c.point ∈ edgeEnds X.quasiRegular e} = {c.fstEdge, c.sndEdge} := by
    ext e
    simp only [newEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hp⟩ => ?_, ?_⟩
    · rcases h with h | h | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd hp (c.free.2 e h)
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, c.point_mem_fstEdge⟩
      · exact ⟨.inr (.inl rfl), c.point_mem_sndEdge⟩
  rw [h, Set.ncard_pair c.fstEdge_ne_sndEdge]

/-- Every other vertex keeps its number of link edges. -/
theorem ncard_of_ne {p : M} (hp : p ≠ c.point) :
    {e ∈ c.newEdges | p ∈ edgeEnds X.quasiRegular e}.ncard =
      {e ∈ X.linkEdges | p ∈ edgeEnds X.quasiRegular e}.ncard := by
  classical
  refine Set.ncard_congr (fun e _ => if e = c.fstEdge ∨ e = c.sndEdge then c.oldEdge else e)
    ?_ ?_ ?_
  · rintro e ⟨he, hpe⟩
    split_ifs with h
    · refine ⟨c.mem, ?_⟩
      rw [c.ends_oldEdge]
      rcases h with rfl | rfl
      · rw [c.ends_fstEdge] at hpe
        simp only [Sym2.mem_iff] at hpe ⊢
        exact .inl (hpe.resolve_right hp)
      · rw [c.ends_sndEdge] at hpe
        simp only [Sym2.mem_iff] at hpe ⊢
        exact .inr (hpe.resolve_left hp)
    · simp only [newEdges, Set.mem_insert_iff, Set.mem_sdiff] at he
      rcases he with he | he | he
      · exact absurd (.inl he) h
      · exact absurd (.inr he) h
      · exact ⟨he.1, hpe⟩
  · rintro e e' ⟨he, hpe⟩ ⟨he', hpe'⟩ h
    simp only [newEdges, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at he he'
    have key : p ∈ edgeEnds X.quasiRegular c.fstEdge →
        p ∈ edgeEnds X.quasiRegular c.sndEdge → False := fun h1 h2 => by
      rw [c.ends_fstEdge, Sym2.mem_iff] at h1
      rw [c.ends_sndEdge, Sym2.mem_iff] at h2
      exact c.fst_ne_snd (cornerPoint_injective X.quasiRegular c.tet
        ((h1.resolve_right hp).symm.trans (h2.resolve_left hp)))
    have hold : ∀ {g}, g ∈ X.linkEdges → ¬(g = c.fstEdge ∨ g = c.sndEdge) := fun hg hor => by
      rcases hor with rfl | rfl
      exacts [c.fstEdge_notMem hg, c.sndEdge_notMem hg]
    rcases he with rfl | rfl | ⟨he, hne⟩ <;> rcases he' with rfl | rfl | ⟨he', hne'⟩
    all_goals first
      | rfl
      | exact (key hpe hpe').elim
      | exact (key hpe' hpe).elim
      | (rw [if_neg (hold he), if_neg (hold he')] at h; exact h)
      | (rw [if_neg (hold he'), if_pos (by simp)] at h; exact absurd h.symm hne')
      | (rw [if_neg (hold he), if_pos (by simp)] at h; exact absurd h hne)
  · rintro e ⟨he, hpe⟩
    by_cases h : e = c.oldEdge
    · subst h
      rw [c.ends_oldEdge, Sym2.mem_iff] at hpe
      rcases hpe with rfl | rfl
      · exact ⟨c.fstEdge, ⟨Set.mem_insert _ _, by simp [c.ends_fstEdge]⟩, by simp⟩
      · exact ⟨c.sndEdge, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          by simp [c.ends_sndEdge]⟩, by simp⟩
    · refine ⟨e, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨he, h⟩), hpe⟩, ?_⟩
      rw [if_neg]
      rintro (rfl | rfl)
      · exact c.fstEdge_notMem he
      · exact c.sndEdge_notMem he

/-- The linked triangulation in which the link goes through the free vertex of the touch. -/
def reroute : LinkedTriangulation M where
  tri := X.tri
  quasiRegular := X.quasiRegular
  linkEdges := c.newEdges
  ncard_ends t a := by
    by_cases h : cornerPoint X.quasiRegular t a = c.point
    · exact .inl (h ▸ c.ncard_point)
    · rw [c.ncard_of_ne h]
      exact X.ncard_ends t a
  nonempty := ⟨c.fstEdge, Set.mem_insert _ _⟩

/-- Rerouting does not change the triangulation. -/
@[simp] theorem tri_reroute : c.reroute.tri = X.tri :=
  rfl

/-- The link edges after rerouting. -/
@[simp] theorem linkEdges_reroute : c.reroute.linkEdges = c.newEdges :=
  rfl

/-- Touches with the same new link edges reroute to the same state. -/
theorem reroute_eq {c d : X.Touch} (h : c.newEdges = d.newEdges) : c.reroute = d.reroute :=
  eq_of_linkEdges rfl (heq_of_eq h)

/-- Touches at one free vertex with the same three edges reroute to the same state. -/
theorem reroute_eq_of_edges {c d : X.Touch} (h₀ : c.oldEdge = d.oldEdge)
    (h₁ : c.fstEdge = d.fstEdge) (h₂ : c.sndEdge = d.sndEdge) : c.reroute = d.reroute :=
  reroute_eq (by simp only [newEdges, h₀, h₁, h₂])

/-- Exchanging the ends gives the same state. -/
theorem reroute_swap : c.swap.reroute = c.reroute :=
  reroute_eq c.newEdges_swap

/-- After rerouting the free vertices are the old ones but the one on the face. -/
theorem isFree_reroute_iff {p : M} : c.reroute.IsFree p ↔ X.IsFree p ∧ p ≠ c.point := by
  constructor
  · rintro ⟨hv, h⟩
    have hne : p ≠ c.point := fun e => h c.fstEdge (Set.mem_insert _ _) (e ▸ c.point_mem_fstEdge)
    refine ⟨⟨hv, fun e he hpe => ?_⟩, hne⟩
    by_cases heq : e = c.oldEdge
    · subst heq
      rw [c.ends_oldEdge, Sym2.mem_iff] at hpe
      rcases hpe with rfl | rfl
      · exact h c.fstEdge (Set.mem_insert _ _) (by simp [c.ends_fstEdge])
      · exact h c.sndEdge (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp [c.ends_sndEdge])
    · exact h e (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨he, heq⟩)) hpe
  · rintro ⟨⟨hv, h⟩, hne⟩
    have hold : p ∉ edgeEnds X.quasiRegular c.oldEdge := h _ c.mem
    rw [c.ends_oldEdge, Sym2.mem_iff, not_or] at hold
    refine ⟨hv, ?_⟩
    rintro e (rfl | rfl | ⟨he, -⟩) hpe
    · change p ∈ edgeEnds X.quasiRegular c.fstEdge at hpe
      rw [c.ends_fstEdge, Sym2.mem_iff] at hpe
      exact hpe.elim hold.1 hne
    · change p ∈ edgeEnds X.quasiRegular c.sndEdge at hpe
      rw [c.ends_sndEdge, Sym2.mem_iff] at hpe
      exact hpe.elim hne hold.2
    · exact h e he hpe

/-- Rerouting lowers the level by one. -/
theorem level_reroute : X.level = c.reroute.level + 1 := by
  have h : {p | c.reroute.IsFree p} = {p | X.IsFree p} \ {c.point} := by
    ext p
    simp [c.isFree_reroute_iff]
  rw [level, level, h]
  exact (Set.ncard_sdiff_singleton_add_one (show c.point ∈ {p | X.IsFree p} from c.free)
    X.finite_setOf_isFree).symm

/-- The points of the rerouted link. -/
theorem carrier_reroute : c.reroute.carrier =
    X.tri.edgeSet c.fstEdge ∪ (X.tri.edgeSet c.sndEdge ∪
      ⋃ e ∈ X.linkEdges \ {c.oldEdge}, X.tri.edgeSet e) := by
  show ⋃ e ∈ c.newEdges, X.tri.edgeSet e = _
  rw [newEdges, Set.biUnion_insert, Set.biUnion_insert]

end Touch

end LinkedTriangulation

end SpineCalculus

end

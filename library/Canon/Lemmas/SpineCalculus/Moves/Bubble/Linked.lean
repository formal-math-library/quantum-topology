/-
Bubbles on linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Crush
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Edges
import Canon.Lemmas.SpineCalculus.Moves.Reroute

/-!
# Bubbles on linked triangulations

A free bubble at a face of a linked triangulation adds one free vertex, the centre of the face,
and leaves the link as it was. A bubble at a face with an edge of the link then reroutes that edge
through the centre and keeps the level; without free vertices it is a bubble H-move.

## Main definitions

* `SpineCalculus.LinkedTriangulation.freeBubble`: the free bubble at a face.
* `SpineCalculus.LinkedTriangulation.BubbleSite`: a face with an edge in the link.
* `SpineCalculus.LinkedTriangulation.BubbleSite.result`: the bubble with the edge rerouted.
* `SpineCalculus.LinkedTriangulation.BubbleSite.hMove`: at level zero, the bubble H-move.

## Main results

* `SpineCalculus.LinkedTriangulation.carrier_freeBubble`,
  `SpineCalculus.LinkedTriangulation.level_freeBubble`.
* `SpineCalculus.LinkedTriangulation.BubbleSite.level_result`,
  `SpineCalculus.LinkedTriangulation.BubbleSite.isFree_result_iff`.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] (X : LinkedTriangulation M) (f : X.tri.Face)

/-- The old edges of the link at a point, after a free bubble. -/
theorem setOf_bubbleEdge_mem_ends (p : M) :
    {e ∈ bubbleEdge X.quasiRegular f '' X.linkEdges |
        p ∈ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular f) e} =
      bubbleEdge X.quasiRegular f '' {e ∈ X.linkEdges | p ∈ edgeEnds X.quasiRegular e} := by
  ext e
  constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, hp⟩
    exact ⟨e₀, ⟨he₀, by rwa [edgeEnds_bubbleEdge] at hp⟩, rfl⟩
  · rintro ⟨e₀, ⟨he₀, hp⟩, rfl⟩
    exact ⟨⟨e₀, he₀, rfl⟩, by rwa [edgeEnds_bubbleEdge]⟩

/-- No old edge ends at the centre of a face. -/
theorem bubbleCentre_notMem_edgeEnds (e : X.tri.Edge) :
    bubbleCentre X.quasiRegular f ∉ edgeEnds X.quasiRegular e := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [edgeEnds_edgeOf _ hab, Sym2.mem_iff]
  exact fun h => h.elim (bubbleCentre_ne _ f t a) (bubbleCentre_ne _ f t b)

/-- The linked triangulation with a free bubble at a face. -/
@[reducible]
def freeBubble : LinkedTriangulation M where
  tri := bubbleTri X.quasiRegular f
  quasiRegular := isQuasiRegular_bubbleTri _ f
  linkEdges := bubbleEdge X.quasiRegular f '' X.linkEdges
  ncard_ends u a := by
    rw [X.setOf_bubbleEdge_mem_ends f,
      Set.ncard_image_of_injective _ (bubbleEdge_injective X.quasiRegular f)]
    obtain t | b := u
    · rw [cornerPoint_bubble_inl]
      exact X.ncard_ends t a
    · rcases eq_or_ne a (bubbleApex f b) with rfl | ha
      · rw [cornerPoint_bubble_apex]
        exact Or.inr ((Set.ncard_eq_zero (Set.toFinite _)).2
          (Set.eq_empty_iff_forall_notMem.2 fun e he => X.bubbleCentre_notMem_edgeEnds f e he.2))
      · rw [cornerPoint_bubble_inr _ f b ha]
        exact X.ncard_ends _ a
  nonempty := X.nonempty.image _

/-- A free bubble leaves the link where it was. -/
theorem carrier_freeBubble : (X.freeBubble f).carrier = X.carrier := by
  show ⋃ e ∈ bubbleEdge X.quasiRegular f '' X.linkEdges, _ = ⋃ e ∈ X.linkEdges, _
  rw [Set.biUnion_image]
  exact Set.iUnion₂_congr fun e _ => edgeSet_bubbleEdge X.quasiRegular f e

/-- After a free bubble the free vertices are the old ones and the centre. -/
theorem isFree_freeBubble_iff {p : M} :
    (X.freeBubble f).IsFree p ↔ X.IsFree p ∨ p = bubbleCentre X.quasiRegular f := by
  constructor
  · rintro ⟨⟨u, a, rfl⟩, h⟩
    have hold : ∀ {t o}, cornerPoint (X.freeBubble f).quasiRegular u a =
        cornerPoint X.quasiRegular t o →
          X.IsFree (cornerPoint (X.freeBubble f).quasiRegular u a) := fun {t o} he => by
      refine ⟨⟨t, o, he.symm⟩, fun e he' hp => h _ (Set.mem_image_of_mem _ he') ?_⟩
      show _ ∈ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular f) _
      rwa [edgeEnds_bubbleEdge]
    obtain t | b := u
    · exact Or.inl (hold (cornerPoint_bubble_inl X.quasiRegular f t a))
    · rcases eq_or_ne a (bubbleApex f b) with rfl | ha
      · exact Or.inr (cornerPoint_bubble_apex X.quasiRegular f b)
      · exact Or.inl (hold (cornerPoint_bubble_inr X.quasiRegular f b ha))
  · rintro (⟨⟨t, a, rfl⟩, h⟩ | rfl)
    · refine ⟨⟨.inl t, a, cornerPoint_bubble_inl X.quasiRegular f t a⟩, ?_⟩
      rintro _ ⟨e, he, rfl⟩ hp
      change _ ∈ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular f) _ at hp
      rw [edgeEnds_bubbleEdge] at hp
      exact h e he hp
    · refine ⟨⟨.inr false, bubbleApex f false, rfl⟩, ?_⟩
      rintro _ ⟨e, _, rfl⟩ hp
      change _ ∈ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular f) _ at hp
      rw [edgeEnds_bubbleEdge] at hp
      exact X.bubbleCentre_notMem_edgeEnds f e hp

/-- The centre of a bubble is no vertex of the old triangulation. -/
theorem not_isFree_bubbleCentre : ¬X.IsFree (bubbleCentre X.quasiRegular f) :=
  fun ⟨⟨t, a, h⟩, _⟩ => bubbleCentre_ne X.quasiRegular f t a h.symm

/-- A free bubble raises the level by one. -/
theorem level_freeBubble : (X.freeBubble f).level = X.level + 1 := by
  have h : {p | (X.freeBubble f).IsFree p} =
      insert (bubbleCentre X.quasiRegular f) {p | X.IsFree p} := by
    ext p
    simp [X.isFree_freeBubble_iff f, or_comm]
  rw [level, h, Set.ncard_insert_of_notMem
    (show bubbleCentre X.quasiRegular f ∉ {p | X.IsFree p} from X.not_isFree_bubbleCentre f)
    X.finite_setOf_isFree, level]

/-- A face with an edge in the link, named for a bubble: `name 3` is the vertex opposite to the
face in the tetrahedron on its first side, `name 0` the vertex of the face off the edge. -/
structure BubbleSite where
  /-- The face. -/
  face : X.tri.Face
  /-- The names of the vertices of the tetrahedron on its first side. -/
  name : Equiv.Perm (Fin 4)
  name_apex : name 3 = bubbleApex face false
  /-- The edge between the vertices named `1` and `2` is in the link. -/
  mem : edgeOf X.tri (bubbleBase face false) (name 1) (name 2) ∈ X.linkEdges

namespace BubbleSite

variable {X} (s : X.BubbleSite)

/-- The new vertex on the first side, the ends of the edge and the face through them. -/
def touch : (X.freeBubble s.face).Touch where
  tet := .inr false
  fst := s.name 1
  mid := bubbleApex s.face false
  snd := s.name 2
  fst_ne_mid := fun h => absurd (s.name.injective (h.trans s.name_apex.symm)) (by decide)
  snd_ne_mid := fun h => absurd (s.name.injective (h.trans s.name_apex.symm)) (by decide)
  fst_ne_snd := s.name.injective.ne (by decide)
  free := (X.isFree_freeBubble_iff s.face).2 (Or.inr rfl)
  mem := by
    refine ⟨_, s.mem, ?_⟩
    rw [bubbleEdge_edgeOf, edgeOf_eq (s.name.injective.ne (by decide : (1 : Fin 4) ≠ 2)),
      edgeOf_eq (s.name.injective.ne (by decide : (1 : Fin 4) ≠ 2))]
    refine Quot.sound ⟨.inr (.inl false), rfl, ?_, rfl, Finset.image_id.symm⟩
    show bubbleApex s.face false ∉ ({s.name 1, s.name 2} : Finset (Fin 4))
    rw [← s.name_apex]
    simp [s.name.injective.eq_iff]

/-- The linked triangulation with the bubble and the edge rerouted through its centre. -/
def result : LinkedTriangulation M :=
  s.touch.reroute

/-- The rerouted edge is the old one. -/
theorem oldEdge_touch : s.touch.oldEdge =
    bubbleEdge X.quasiRegular s.face (edgeOf X.tri (bubbleBase s.face false) (s.name 1)
      (s.name 2)) := by
  have h : (1 : Fin 4) ≠ 2 := by decide
  show edgeOf (bubbleTri X.quasiRegular s.face) (.inr false) (s.name 1) (s.name 2) = _
  rw [bubbleEdge_edgeOf, edgeOf_eq (s.name.injective.ne h), edgeOf_eq (s.name.injective.ne h)]
  refine (Quot.sound ⟨.inr (.inl false), rfl, ?_, rfl, Finset.image_id.symm⟩).symm
  show bubbleApex s.face false ∉ ({s.name 1, s.name 2} : Finset (Fin 4))
  rw [← s.name_apex]
  simp [s.name.injective.eq_iff]

/-- A bubble at a link edge keeps the level. -/
theorem level_result : s.result.level = X.level := by
  have h := s.touch.level_reroute
  rw [X.level_freeBubble] at h
  exact (Nat.succ.inj h).symm

/-- A bubble at a link edge keeps the free vertices. -/
theorem isFree_result_iff {p : M} : s.result.IsFree p ↔ X.IsFree p := by
  show s.touch.reroute.IsFree p ↔ _
  rw [s.touch.isFree_reroute_iff, X.isFree_freeBubble_iff]
  refine ⟨fun ⟨h, hne⟩ => h.resolve_right hne, fun h => ⟨.inl h, ?_⟩⟩
  intro e
  exact X.not_isFree_bubbleCentre s.face (e ▸ h :)

/-- An old edge is in the new link when it is in the old one and is not the rerouted edge. -/
theorem bubbleEdge_mem_result_iff (e : X.tri.Edge) :
    bubbleEdge X.quasiRegular s.face e ∈ s.result.linkEdges ↔
      e ∈ X.linkEdges ∧ e ≠ edgeOf X.tri (bubbleBase s.face false) (s.name 1) (s.name 2) := by
  have hinj := bubbleEdge_injective X.quasiRegular s.face
  show _ ∈ s.touch.newEdges ↔ _
  simp only [Touch.newEdges, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    s.oldEdge_touch]
  constructor
  · rintro (h | h | ⟨⟨e', he', h⟩, hne⟩)
    · refine absurd h.symm (bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face s.touch.fst_ne_mid e ∘
        Eq.trans ?_)
      exact edgeOf_swap _ _ _
    · exact absurd h.symm (bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face s.touch.snd_ne_mid e)
    · obtain rfl := hinj h
      exact ⟨he', fun he => hne (congrArg _ he)⟩
  · rintro ⟨he, hne⟩
    exact Or.inr (Or.inr ⟨Set.mem_image_of_mem _ he, fun h => hne (hinj h)⟩)

/-- The spokes to the ends of the rerouted edge are in the new link, the third is not. -/
theorem bubbleSpoke_mem_result_iff {a : Fin 4} (ha : a ≠ 3) :
    bubbleSpoke X.quasiRegular s.face (s.name a) ∈ s.result.linkEdges ↔ a ≠ 0 := by
  have hne : ∀ {b : Fin 4}, b ≠ 3 → s.name b ≠ bubbleApex s.face false := fun hb h =>
    hb (s.name.injective (h.trans s.name_apex.symm))
  show _ ∈ s.touch.newEdges ↔ _
  constructor
  · rintro h rfl
    simp only [Touch.newEdges, Set.mem_insert_iff, Set.mem_sdiff] at h
    have hends := edgeEnds_bubbleSpoke X.quasiRegular s.face (hne (b := 0) (by decide))
    have key : ∀ b : Fin 4, b ≠ 3 → b ≠ 0 →
        bubbleSpoke X.quasiRegular s.face (s.name 0) ≠ bubbleSpoke X.quasiRegular s.face
          (s.name b) := by
      intro b hb3 hb0 he
      rw [he, edgeEnds_bubbleSpoke X.quasiRegular s.face (hne hb3), Sym2.congr_right] at hends
      exact hb0 (s.name.injective (cornerPoint_injective X.quasiRegular _ hends))
    rcases h with h | h | ⟨⟨e', -, h⟩, -⟩
    · exact key 1 (by decide) (by decide) (h.trans (edgeOf_swap _ _ _))
    · exact key 2 (by decide) (by decide) h
    · exact bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face (hne ha) e' h.symm
  · intro h0
    obtain rfl | rfl : a = 1 ∨ a = 2 := by revert a; decide
    · exact Set.mem_insert_iff.2 (Or.inl (edgeOf_swap _ _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Without free vertices a bubble at a link edge is a bubble H-move. -/
def hMove (h : X.level = 0) : BubbleHMove (X.toHTriangulation h)
    (s.result.toHTriangulation (s.level_result.trans h)) where
  toBubbleMove := bubbleMove X.quasiRegular s.face false s.name s.name_apex
  crushes := crushesTo_bubbleTri X.quasiRegular s.face
  old_mem := by
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have := s.mem
    rwa [edgeOf_eq (s.name.injective.ne h12)] at this
  link_iff t e := by
    refine (s.bubbleEdge_mem_result_iff (X.tri.edge t e)).trans ?_
    rw [edgeOf_eq (s.name.injective.ne (by decide : (1 : Fin 4) ≠ 2))]
    rfl
  rerouted a ha := by
    have hne : bubbleApex s.face false ≠ s.name a := fun e =>
      ha (s.name.injective (e.symm.trans s.name_apex.symm))
    rw [← s.bubbleSpoke_mem_result_iff ha, bubbleSpoke, edgeOf_eq hne]
    refine iff_of_eq (congrArg (fun z => (bubbleTri X.quasiRegular s.face).edge (.inr false) z ∈
      s.result.linkEdges) (Subtype.ext ?_))
    show ({s.name 3, s.name a} : Finset (Fin 4)) = _
    rw [s.name_apex]

end BubbleSite

end LinkedTriangulation

end SpineCalculus

end

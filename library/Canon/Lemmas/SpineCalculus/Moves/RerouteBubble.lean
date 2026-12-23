/-
Rerouting commutes with bubbles.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Linked
import Canon.Lemmas.SpineCalculus.Moves.RerouteCommute

/-!
# Rerouting commutes with bubbles

Every old tetrahedron is kept by a bubble with its corners and its edges, so rerouting at a face
with another edge of the link commutes with a bubble. At the face of the bubble itself, rerouting
through the third vertex after the bubble is a bubble at the first new edge after rerouting.

## Main results

* `SpineCalculus.LinkedTriangulation.BubbleSite.exists_reroute_result`: another link edge.
* `SpineCalculus.LinkedTriangulation.BubbleSite.exists_reroute_result_self`: the bubbled face.
-/

noncomputable section

open TuraevViro Set Equiv

namespace SpineCalculus.LinkedTriangulation.BubbleSite

variable {M : Type*} [TopologicalSpace M] [T2Space M] {X : LinkedTriangulation M} (s : X.BubbleSite)

/-- The edge of the link at which a bubble is made. -/
def linkEdge : X.tri.Edge :=
  edgeOf X.tri (bubbleBase s.face false) (s.name 1) (s.name 2)

omit [T2Space M] in
/-- A vertex of the face is not the opposite one. -/
theorem name_ne_apex {a : Fin 4} (ha : a ≠ 3) : s.name a ≠ bubbleApex s.face false := fun h =>
  ha (s.name.injective (h.trans s.name_apex.symm))

/-- An edge of the face in the new tetrahedron is the old one. -/
theorem bubbleEdge_edgeOf_face {a b : Fin 4} (hab : a ≠ b) (ha : a ≠ 3) (hb : b ≠ 3) :
    edgeOf (X.freeBubble s.face).tri (.inr false) (s.name a) (s.name b) =
      bubbleEdge X.quasiRegular s.face (edgeOf X.tri (bubbleBase s.face false) (s.name a)
        (s.name b)) := by
  have h := s.name.injective.ne hab
  rw [bubbleEdge_edgeOf, edgeOf_eq h, edgeOf_eq h]
  refine (Quot.sound ⟨.inr (.inl false), rfl, ?_, rfl, Finset.image_id.symm⟩).symm
  show bubbleApex s.face false ∉ ({s.name a, s.name b} : Finset (Fin 4))
  simp [(s.name_ne_apex ha).symm, (s.name_ne_apex hb).symm]

/-- The edges to the centre are spokes. -/
theorem fstEdge_touch : s.touch.fstEdge = bubbleSpoke X.quasiRegular s.face (s.name 1) :=
  edgeOf_swap _ _ _

/-- The link edges after a bubble. -/
theorem linkEdges_result :
    s.result.linkEdges = bubbleEdge X.quasiRegular s.face '' (X.linkEdges \ {s.linkEdge}) ∪
      {s.touch.fstEdge, s.touch.sndEdge} := by
  show s.touch.newEdges = _
  rw [Touch.newEdges, image_sdiff (bubbleEdge_injective X.quasiRegular s.face), image_singleton,
    s.oldEdge_touch]
  ext e
  simp only [mem_insert_iff, mem_union, mem_singleton_iff, linkEdge]
  tauto

/-- A spoke is no old edge. -/
theorem bubbleEdge_notMem (e : X.tri.Edge) :
    bubbleEdge X.quasiRegular s.face e ∉
      ({s.touch.fstEdge, s.touch.sndEdge} : Set (X.freeBubble s.face).tri.Edge) := by
  rintro (h | h)
  · exact bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face
      (s.name_ne_apex (by decide : (1 : Fin 4) ≠ 3))
      e (s.fstEdge_touch.symm.trans h.symm)
  · exact bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face
      (s.name_ne_apex (by decide : (2 : Fin 4) ≠ 3))
      e h.symm

/-- The site of the same bubble after rerouting at another edge of the link. -/
@[reducible]
def rerouteSite (c : X.Touch) (h : c.oldEdge ≠ s.linkEdge) : c.reroute.BubbleSite where
  face := s.face
  name := s.name
  name_apex := s.name_apex
  mem := Or.inr (Or.inr ⟨s.mem, Ne.symm h⟩)

/-- Rerouting at another edge of the link commutes with a bubble. -/
theorem exists_reroute_result (c : X.Touch) (h : c.oldEdge ≠ s.linkEdge) :
    ∃ c' : s.result.Touch, c'.point = c.point ∧ (s.rerouteSite c h).result = c'.reroute := by
  have hne : ∀ e, e ∈ X.linkEdges → c.point ∉ edgeEnds X.quasiRegular e := c.free.2
  have hpN : ∀ e ∈ ({s.touch.fstEdge, s.touch.sndEdge} : Set s.result.tri.Edge),
      c.point ∉ edgeEnds s.result.quasiRegular e := by
    intro e he
    have hend := hne _ s.mem
    rw [edgeEnds_edgeOf _ (s.name.injective.ne (by decide : (1 : Fin 4) ≠ 2)), Sym2.mem_iff,
      not_or] at hend
    have hu : c.point ≠ bubbleCentre X.quasiRegular s.face :=
      fun e => (bubbleCentre_ne X.quasiRegular s.face c.tet c.mid) e.symm
    rcases he with rfl | rfl
    · rw [s.fstEdge_touch]
      show c.point ∉ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular s.face) _
      rw [edgeEnds_bubbleSpoke _ _ (s.name_ne_apex (by decide)), Sym2.mem_iff, not_or]
      exact ⟨hu, hend.1⟩
    · show c.point ∉ edgeEnds (isQuasiRegular_bubbleTri X.quasiRegular s.face)
        (bubbleSpoke X.quasiRegular s.face (s.name 2))
      rw [edgeEnds_bubbleSpoke _ _ (s.name_ne_apex (by decide)), Sym2.mem_iff, not_or]
      exact ⟨hu, hend.2⟩
  obtain ⟨c', hc', hnew⟩ := c.exists_image (Y := s.result)
    ((bubbleEdge_injective X.quasiRegular s.face).injOn)
    (fun e _ => edgeEnds_bubbleEdge X.quasiRegular s.face e) s.linkEdges_result
    (fun e _ => s.bubbleEdge_notMem e) hpN h
    (fun e => c.fstEdge_notMem (by rw [mem_singleton_iff.1 e]; exact s.mem))
    (fun e => c.sndEdge_notMem (by rw [mem_singleton_iff.1 e]; exact s.mem))
    (u := .inl c.tet) c.fst_ne_mid c.snd_ne_mid c.fst_ne_snd
    (cornerPoint_bubble_inl X.quasiRegular s.face c.tet c.mid)
    (bubbleEdge_edgeOf X.quasiRegular s.face _ _ _).symm
    (bubbleEdge_edgeOf X.quasiRegular s.face _ _ _).symm
    (bubbleEdge_edgeOf X.quasiRegular s.face _ _ _).symm
  refine ⟨c', hc', eq_of_linkEdges rfl (heq_of_eq ?_)⟩
  rw [(s.rerouteSite c h).linkEdges_result]
  show _ = c'.newEdges
  rw [hnew]
  rfl

/-- The touch at the face of a bubble whose third vertex is free. -/
@[reducible]
def faceTouch (hv : X.IsFree (cornerPoint X.quasiRegular (bubbleBase s.face false) (s.name 0))) :
    X.Touch where
  tet := bubbleBase s.face false
  fst := s.name 1
  mid := s.name 0
  snd := s.name 2
  fst_ne_mid := s.name.injective.ne (by decide)
  snd_ne_mid := s.name.injective.ne (by decide)
  fst_ne_snd := s.name.injective.ne (by decide)
  free := hv
  mem := s.mem

variable (hv : X.IsFree (cornerPoint X.quasiRegular (bubbleBase s.face false) (s.name 0)))

/-- The bubble at the first new edge after rerouting at the face. -/
@[reducible]
def faceSite : (s.faceTouch hv).reroute.BubbleSite where
  face := s.face
  name := s.name * swap 0 2
  name_apex := s.name_apex
  mem := Or.inl rfl

/-- At the face of a bubble with a free third vertex, rerouting after the bubble is a bubble after
rerouting. -/
theorem exists_reroute_result_self :
    ∃ c' : s.result.Touch,
      c'.point = cornerPoint X.quasiRegular (bubbleBase s.face false) (s.name 0) ∧
        (s.faceSite hv).result = c'.reroute := by
  have hp := cornerPoint_bubble_inr X.quasiRegular s.face false
    (s.name_ne_apex (by decide : (0 : Fin 4) ≠ 3))
  let c' : s.result.Touch :=
    { tet := .inr false, fst := bubbleApex s.face false, mid := s.name 0, snd := s.name 2
      fst_ne_mid := (s.name_ne_apex (by decide)).symm
      snd_ne_mid := s.name.injective.ne (by decide)
      fst_ne_snd := (s.name_ne_apex (by decide)).symm
      free := hp.symm ▸ s.isFree_result_iff.2 hv
      mem := Or.inr (Or.inl rfl) }
  refine ⟨c', hp, eq_of_linkEdges rfl (heq_of_eq ?_)⟩
  rw [(s.faceSite hv).linkEdges_result]
  show _ = c'.newEdges
  refine ((s.faceTouch hv).newEdges_bubble c' (sa := s.touch.fstEdge) (sb := s.touch.sndEdge)
    (sv := bubbleSpoke X.quasiRegular s.face (s.name 0)) s.linkEdges_result
    (fun e he => bubbleSpoke_ne_bubbleEdge X.quasiRegular s.face
      (s.name_ne_apex (by decide : (2 : Fin 4) ≠ 3)) e he.symm) ?_ rfl rfl
    (s.bubbleEdge_edgeOf_face (by decide) (by decide) (by decide))).symm
  exact s.touch.fstEdge_ne_sndEdge

end SpineCalculus.LinkedTriangulation.BubbleSite

end

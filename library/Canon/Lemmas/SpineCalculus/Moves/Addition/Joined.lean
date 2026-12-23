/-
An added free vertex is joined to a bubble that can be absorbed.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Bubble
import Canon.Lemmas.SpineCalculus.Moves.Addition.SamePlace
import Canon.Lemmas.SpineCalculus.Moves.Steps

/-!
# An added free vertex is joined to a bubble

All states got by adding a free vertex to one linked triangulation of a connected space are joined,
through bubbles at the faces, by isotopies that carry the new vertex along and by growing moves. A
bubble at a face with an edge of the link absorbs its centre, and what is left is a bubble step.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Marked.JoinStep`: a move that carries the mark or a growing
  move.

## Main results

* `SpineCalculus.LinkedTriangulation.Add.eqvGen_bubbleMarked`: joined to every bubble.
* `SpineCalculus.LinkedTriangulation.Add.exists_red`: the addition can be undone up to moves.
-/

noncomputable section

open Relation TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop} {X : LinkedTriangulation M}

/-- Three different vertices have the numbers `1`, `2`, `3` in some order of the vertices. -/
theorem exists_perm_three : ∀ a c o : Fin 4, a ≠ c → a ≠ o → c ≠ o →
    ∃ nm : Equiv.Perm (Fin 4), nm 1 = a ∧ nm 2 = c ∧ nm 3 = o := by
  decide +kernel

/-- A move that carries the mark along, or a growing move. -/
abbrev Marked.JoinStep (R : LinkedTriangulation M → LinkedTriangulation M → Prop)
    (Q Q' : Marked M) : Prop :=
  MarkedMove R Q Q' ∨ Marked.Grow Q Q'

/-- States that the identity carries to each other with the same mark are joined by one step. -/
theorem Marked.joinStep_of_carrying {P Q : Marked M}
    (h : Nonempty (Carrying (Homeomorph.refl M) P.base Q.base)) (hm : P.mark = Q.mark) :
    Marked.JoinStep R P Q :=
  Or.inl (Or.inl ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, h, hm⟩)

/-- The marked state after the 1–4 move at the tetrahedron on a side of a face, named for it. -/
def sideMarked (X : LinkedTriangulation M) (f : X.tri.Face) (b : Bool) : Marked M :=
  (X.centreSite (bubbleBase f b) (sideOrder (bubbleApex f b) 0)).addMarked
    (sideOrders (bubbleApex f b)) (by decide)

/-- A 1–4 move is joined to the bubble at each face of its tetrahedron. -/
theorem eqvGen_sideMarked_bubbleMarked (X : LinkedTriangulation M) (f : X.tri.Face) (b : Bool) :
    EqvGen (Marked.JoinStep R) (X.sideMarked f b) (X.bubbleMarked f) := by
  obtain ⟨h, hc, h0, hC, hm, -⟩ := X.exists_isotopy_pillow f b
  refine EqvGen.trans _ ((X.bubbleMarked f).grown (X.pillowSite f b)
    (sideOrders (bubbleApex f b))) _ (.rel _ _ (Or.inl (Or.inl ⟨h, hc, h0, hC, hm⟩))) ?_
  exact .symm _ _ (.rel _ _ (Or.inr (X.grow_pillowSite f b)))

/-- Every addition at the tetrahedron on a side of a face is joined to the bubble there. -/
theorem Add.eqvGen_bubbleMarked_of_eq {P : Marked M} {Q : Finset (Fin 5)} (s : X.FlipSite Q)
    (ord : ↥Qᶜ → Equiv.Perm (Fin 4)) (hQ : Q.card = 1)
    (hC : Nonempty (Carrying (Homeomorph.refl M) (s.flip ord) P.base)) (hm : P.mark = s.centre)
    (f : X.tri.Face) (b : Bool) (ht : s.tet ⟨_, s.nonempty.choose_spec⟩ = bubbleBase f b) :
    EqvGen (Marked.JoinStep R) P (X.bubbleMarked f) := by
  obtain ⟨C⟩ := hC
  obtain ⟨D⟩ := s.nonempty_carrying_centreSite ord hQ ⟨_, s.nonempty.choose_spec⟩
    (sideOrder (bubbleApex f b) 0) (sideOrders (bubbleApex f b))
  rw [ht] at D
  refine EqvGen.trans _ (X.sideMarked f b) _
    (.rel _ _ (Marked.joinStep_of_carrying ⟨C.symm.trans D⟩ ?_))
    (X.eqvGen_sideMarked_bubbleMarked f b)
  rw [hm]
  show point X.tri X.quasiRegular.1 _ _ = point X.tri X.quasiRegular.1 _ _
  rw [ht]

/-- Bubbles at two faces of one tetrahedron are joined. -/
theorem eqvGen_bubbleMarked_bubbleMarked {f f' : X.tri.Face} {b b' : Bool}
    (h : bubbleBase f b = bubbleBase f' b') :
    EqvGen (Marked.JoinStep R) (X.bubbleMarked f) (X.bubbleMarked f') := by
  have hP := X.eqvGen_sideMarked_bubbleMarked (R := R) f b
  refine (hP.symm _ _).trans _ _ _ ?_
  exact Add.eqvGen_bubbleMarked_of_eq _ _ (by decide) ⟨Carrying.refl _⟩ rfl f' b' h

/-- In a connected space the bubbles at all faces are joined. -/
theorem eqvGen_bubbleMarked [PreconnectedSpace M] (X : LinkedTriangulation M)
    (f f' : X.tri.Face) :
    EqvGen (Marked.JoinStep R) (X.bubbleMarked f) (X.bubbleMarked f') := by
  let S : Set X.tri.Tet := {t | ∀ g b, bubbleBase g b = t →
    EqvGen (Marked.JoinStep R) (X.bubbleMarked f) (X.bubbleMarked g)}
  have hS : ∀ t ∈ S, ∀ a, (X.tri.neighbourSide t a).1 ∈ S := by
    intro t ht a g b hg
    obtain ⟨g₀, c, hc⟩ := X.tri.exists_side_eq (t, a)
    obtain ⟨rfl, rfl⟩ : bubbleBase g₀ c = t ∧ bubbleApex g₀ c = a := Prod.ext_iff.1 hc
    rw [neighbourSide_bubbleBase] at hg
    exact (ht g₀ c rfl).trans _ _ _ (eqvGen_bubbleMarked_bubbleMarked (b := !c) hg.symm)
  exact mem_of_neighbourSide_mem hS ⟨bubbleBase f false,
    fun g b hg => eqvGen_bubbleMarked_bubbleMarked hg.symm⟩ (bubbleBase f' false) f' false rfl

/-- An addition is joined to the bubble at every face. -/
theorem Add.eqvGen_bubbleMarked [PreconnectedSpace M] {P : Marked M} (h : X.Add P)
    (f : X.tri.Face) : EqvGen (Marked.JoinStep R) P (X.bubbleMarked f) := by
  obtain ⟨Q, s, ord, hQ, hC, hm⟩ := h
  obtain ⟨g, b, hg⟩ := X.tri.exists_side_eq (s.tet ⟨_, s.nonempty.choose_spec⟩, 0)
  exact (Add.eqvGen_bubbleMarked_of_eq s ord hQ hC hm g b (congrArg Prod.fst hg).symm).trans _ _ _
    (LinkedTriangulation.eqvGen_bubbleMarked X g f)

omit [T2Space M] in
/-- An edge of the link at a tetrahedron is the edge of a bubble site on a face of it. -/
theorem exists_bubbleSite_of_mem (X : LinkedTriangulation M) {t : X.tri.Tet} {a c : Fin 4}
    (hac : a ≠ c) (he : edgeOf X.tri t a c ∈ X.linkEdges) :
    ∃ (s : X.BubbleSite) (d : Bool), bubbleBase s.face d = t ∧
      edgeOf X.tri (bubbleBase s.face false) (s.name 1) (s.name 2) = edgeOf X.tri t a c := by
  obtain ⟨o, hoa, hoc, -⟩ := Bubble.exists_ne_three a c c
  obtain ⟨g, d, hg⟩ := X.tri.exists_side_eq (t, o)
  obtain ⟨rfl, rfl⟩ : bubbleBase g d = t ∧ bubbleApex g d = o := Prod.ext_iff.1 hg
  obtain ⟨a', c', hac', ha', hc', he'⟩ : ∃ a' c', a' ≠ c' ∧ a' ≠ bubbleApex g false ∧
      c' ≠ bubbleApex g false ∧
        edgeOf X.tri (bubbleBase g false) a' c' = edgeOf X.tri (bubbleBase g d) a c := by
    cases d
    · exact ⟨a, c, hac, hoa.symm, hoc.symm, rfl⟩
    · have hga : ∀ i, i ≠ bubbleApex g true → (X.tri.perm g).symm i ≠ bubbleApex g false :=
        fun i hi h => hi (by
          rw [← (X.tri.perm g).apply_symm_apply i, h]
          exact X.tri.perm_apex g)
      refine ⟨_, _, (X.tri.perm g).symm.injective.ne hac, hga a hoa.symm, hga c hoc.symm, ?_⟩
      rw [edgeOf_eq hac, edgeOf_eq ((X.tri.perm g).symm.injective.ne hac)]
      refine Quot.sound ⟨g, rfl, ?_, rfl, ?_⟩
      · simpa using ⟨(hga a hoa.symm).symm, (hga c hoc.symm).symm⟩
      · simp [Finset.image_insert]
  obtain ⟨nm, h1, h2, h3⟩ : ∃ nm : Equiv.Perm (Fin 4),
      nm 1 = a' ∧ nm 2 = c' ∧ nm 3 = bubbleApex g false :=
    exists_perm_three _ _ _ hac' ha' hc'
  subst h1; subst h2
  exact ⟨⟨g, nm, h3, he' ▸ he⟩, d, rfl, he'⟩

omit [T2Space M] in
/-- Some face has an edge of the link. -/
theorem exists_bubbleSite (X : LinkedTriangulation M) : Nonempty X.BubbleSite := by
  obtain ⟨e, he⟩ := X.nonempty
  obtain ⟨t, a, c, hac, rfl⟩ := exists_edgeOf_eq e
  exact ⟨(X.exists_bubbleSite_of_mem hac he).choose⟩

/-- An addition is joined to a marked state that absorbs its mark with a bubble step of the
triangulation before as result. -/
theorem Add.exists_red [PreconnectedSpace M] {P : Marked M} (h : X.Add P) :
    ∃ (P' : Marked M) (y : LinkedTriangulation M),
      EqvGen (Marked.JoinStep IsStep) P P' ∧ P'.Red y ∧ EqvGen (Move IsStep) X y := by
  obtain ⟨s⟩ := exists_bubbleSite X
  exact ⟨X.bubbleMarked s.face, s.result, h.eqvGen_bubbleMarked s.face,
    ⟨s.touch, rfl, rfl⟩, .rel _ _ (Or.inr (Or.inr ⟨s, ⟨Carrying.refl _⟩⟩))⟩

end SpineCalculus.LinkedTriangulation

end

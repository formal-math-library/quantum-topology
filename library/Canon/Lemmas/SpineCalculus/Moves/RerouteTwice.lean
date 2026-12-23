/-
Two reroutings, and reroutings in kept tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.Moves.RerouteFlip

/-!
# Two reroutings

Two touches at different free vertices and at different edges of the link can be rerouted one after
the other, and the order does not matter. A touch in a tetrahedron that a flip keeps is a touch
after the flip, and rerouting there commutes with the flip.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Touch.after`: a touch after rerouting at another one.
* `SpineCalculus.LinkedTriangulation.FlipSite.keptTouch`: a touch in a kept tetrahedron.

## Main results

* `SpineCalculus.LinkedTriangulation.Touch.reroute_after_comm`
* `SpineCalculus.LinkedTriangulation.FlipSite.flip_rerouteSite_kept`
-/

noncomputable section

open Finset Equiv TuraevViro SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M}

namespace Touch

/-- A touch at another free vertex and another link edge, after rerouting. -/
def after (c d : X.Touch) (hp : d.point ≠ c.point) (he : d.oldEdge ≠ c.oldEdge) :
    c.reroute.Touch where
  tet := d.tet
  fst := d.fst
  mid := d.mid
  snd := d.snd
  fst_ne_mid := d.fst_ne_mid
  snd_ne_mid := d.snd_ne_mid
  fst_ne_snd := d.fst_ne_snd
  free := c.isFree_reroute_iff.2 ⟨d.free, hp⟩
  mem := Or.inr (Or.inr ⟨d.mem, he⟩)

/-- The two reroutings can be exchanged. -/
theorem reroute_after_comm (c d : X.Touch) (hp : d.point ≠ c.point) (he : d.oldEdge ≠ c.oldEdge) :
    (c.after d hp he).reroute = (d.after c hp.symm he.symm).reroute := by
  suffices key : ∀ e : X.tri.Edge,
      e ∈ insert d.fstEdge (insert d.sndEdge (c.newEdges \ {d.oldEdge})) ↔
        e ∈ insert c.fstEdge (insert c.sndEdge (d.newEdges \ {c.oldEdge})) from
    eq_of_linkEdges rfl (heq_of_eq (Set.ext key))
  intro e
  have hc₁ : c.fstEdge ≠ d.oldEdge := fun h => c.fstEdge_notMem (h ▸ d.mem)
  have hc₂ : c.sndEdge ≠ d.oldEdge := fun h => c.sndEdge_notMem (h ▸ d.mem)
  have hd₁ : d.fstEdge ≠ c.oldEdge := fun h => d.fstEdge_notMem (h ▸ c.mem)
  have hd₂ : d.sndEdge ≠ c.oldEdge := fun h => d.sndEdge_notMem (h ▸ c.mem)
  simp only [newEdges, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  rcases eq_or_ne e c.fstEdge with h | h
  · subst h
    simp [hc₁]
  rcases eq_or_ne e c.sndEdge with h' | h'
  · subst h'
    simp [hc₂]
  rcases eq_or_ne e d.fstEdge with h'' | h''
  · subst h''
    simp [hd₁]
  rcases eq_or_ne e d.sndEdge with h₃ | h₃
  · subst h₃
    simp [hd₂]
  simp [h, h', h'', h₃, and_assoc, and_comm, and_left_comm]

end Touch

namespace FlipSite

variable [T2Space M] {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))
  (c : X.Touch) (hc : c.tet ∉ Set.range s.tet)

/-- A touch in a kept tetrahedron after the flip. -/
def keptTouch : (s.flip ord).Touch where
  tet := .inl ⟨c.tet, hc⟩
  fst := c.fst
  mid := c.mid
  snd := c.snd
  fst_ne_mid := c.fst_ne_mid
  snd_ne_mid := c.snd_ne_mid
  fst_ne_snd := c.fst_ne_snd
  free := (isFree_iff_notMem_carrier _).2 ⟨⟨.inl ⟨c.tet, hc⟩, c.mid, rfl⟩, by
    rw [s.carrier_flip ord]
    exact (X.isFree_iff_notMem_carrier.1 c.free).2⟩
  mem := (s.mem_linkEdges_flip_iff ord
    (s.toPatch.edgeSet_flipped_inl ord _ _ _ ⟨c.tet, hc⟩ c.fst_ne_snd)).2 c.mem

/-- The site after rerouting in a kept tetrahedron. -/
@[reducible]
def keptSite : c.reroute.FlipSite P :=
  s.rerouteSite c (s.not_removed_edgeOf hc c.fst_ne_mid)
    (s.not_removed_edgeOf hc c.snd_ne_mid.symm)

/-- Rerouting in a kept tetrahedron commutes with the flip. -/
theorem flip_rerouteSite_kept :
    (s.keptSite c hc).flip ord = (s.keptTouch ord c hc).reroute := by
  have key : ∀ {a b : Fin 4}, a ≠ b → edgeOf (s.flipTri ord) (.inl ⟨c.tet, hc⟩) a b =
      s.flipEdge ord (edgeOf X.tri c.tet a b) := fun hab =>
    s.eq_flipEdge ord (s.toPatch.edgeSet_flipped_inl ord _ _ _ ⟨c.tet, hc⟩ hab)
  have hY : (s.flip ord).linkEdges =
      s.flipEdge ord '' (X.linkEdges \ {e | s.toPatch.Removed e}) ∪ ∅ := by
    have hd : X.linkEdges \ {e | s.toPatch.Removed e} = X.linkEdges :=
      sdiff_eq_left.2 (Set.disjoint_left.2 fun e he hr => s.notMem e he hr)
    rw [Set.union_empty, hd, s.linkEdges_flip_eq ord]
  have hnew := c.newEdges_eq_image (s.keptTouch ord c hc) (s.injOn_flipEdge ord) hY
    (fun _ _ => Set.notMem_empty _) (s.notMem _ c.mem) (s.not_removed_edgeOf hc c.fst_ne_mid)
    (s.not_removed_edgeOf hc c.snd_ne_mid.symm) (key c.fst_ne_snd) (key c.fst_ne_mid)
    (key c.snd_ne_mid.symm)
  refine eq_of_linkEdges rfl (heq_of_eq ?_)
  have hd : c.newEdges \ {e | s.toPatch.Removed e} = c.newEdges :=
    sdiff_eq_left.2 (Set.disjoint_left.2 fun e he hr => (s.keptSite c hc).notMem e he hr)
  rw [(s.keptSite c hc).linkEdges_flip_eq ord]
  show _ = (s.keptTouch ord c hc).newEdges
  rw [hnew, Set.union_empty]
  exact congrArg _ hd.symm

end FlipSite

end SpineCalculus.LinkedTriangulation

end

/-
Rerouting commutes with local moves.
-/
import Canon.Lemmas.SpineCalculus.Moves.Reroute

/-!
# Rerouting commutes with local moves

A flip or a bubble gives a map `ι` of the edges that survive it, those outside a set `R`, and it
takes the link to the images of the surviving link edges together with a set `N` of new edges. If
the touched face survives with its three edges, then rerouting before and after the step gives
link edges related in the same way. A bubble at the touched face itself reroutes to a bubble at
one of the two new edges.

## Main results

* `SpineCalculus.LinkedTriangulation.Touch.newEdges_eq_image`: rerouting commutes with the step.
* `SpineCalculus.LinkedTriangulation.Touch.exists_image`: a surviving touch after the step.
* `SpineCalculus.LinkedTriangulation.Touch.newEdges_bubble`: a bubble at the touched face.
-/

open TuraevViro Set

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X Y : LinkedTriangulation M}
  {ι : X.tri.Edge → Y.tri.Edge} {R : Set X.tri.Edge} {N : Set Y.tri.Edge}

/-- A free vertex stays free after a step if it is an end of no new edge. -/
theorem isFree_of_edges (hends : ∀ e ∉ R, edgeEnds Y.quasiRegular (ι e) = edgeEnds X.quasiRegular e)
    (hY : Y.linkEdges = ι '' (X.linkEdges \ R) ∪ N) {p : M} (hp : X.IsFree p)
    (hcorner : ∃ t a, cornerPoint Y.quasiRegular t a = p)
    (hN : ∀ e ∈ N, p ∉ edgeEnds Y.quasiRegular e) : Y.IsFree p := by
  refine ⟨hcorner, fun e he => ?_⟩
  rw [hY] at he
  rcases he with ⟨e₀, ⟨he₀, hR⟩, rfl⟩ | he
  · rw [hends e₀ hR]
    exact hp.2 e₀ he₀
  · exact hN e he

namespace Touch

/-- If the three edges of a touched face survive, rerouting commutes with the step on link
edges. -/
theorem newEdges_eq_image (c : X.Touch) (c' : Y.Touch) (hι : InjOn ι Rᶜ)
    (hY : Y.linkEdges = ι '' (X.linkEdges \ R) ∪ N) (hN : ∀ e ∉ R, ι e ∉ N)
    (h₀ : c.oldEdge ∉ R) (h₁ : c.fstEdge ∉ R) (h₂ : c.sndEdge ∉ R)
    (he₀ : c'.oldEdge = ι c.oldEdge) (he₁ : c'.fstEdge = ι c.fstEdge)
    (he₂ : c'.sndEdge = ι c.sndEdge) :
    c'.newEdges = ι '' (c.newEdges \ R) ∪ N := by
  rw [newEdges, newEdges, hY, he₀, he₁, he₂, union_sdiff_distrib,
    sdiff_singleton_eq_self (hN _ h₀), ← image_singleton, ← InjOn.image_sdiff_subset,
    insert_sdiff_of_notMem _ h₁, insert_sdiff_of_notMem _ h₂, image_insert_eq, image_insert_eq,
    insert_union, insert_union, sdiff_sdiff, sdiff_sdiff, union_comm R]
  · exact hι.mono fun e he => he.2
  · exact singleton_subset_iff.2 ⟨c.mem, h₀⟩

/-- A touch whose face survives gives one after the step, and rerouting commutes. -/
theorem exists_image (c : X.Touch) (hι : InjOn ι Rᶜ)
    (hends : ∀ e ∉ R, edgeEnds Y.quasiRegular (ι e) = edgeEnds X.quasiRegular e)
    (hY : Y.linkEdges = ι '' (X.linkEdges \ R) ∪ N) (hN : ∀ e ∉ R, ι e ∉ N)
    (hpN : ∀ e ∈ N, c.point ∉ edgeEnds Y.quasiRegular e)
    (h₀ : c.oldEdge ∉ R) (h₁ : c.fstEdge ∉ R) (h₂ : c.sndEdge ∉ R)
    {u : Y.tri.Tet} {i j k : Fin 4} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hp : cornerPoint Y.quasiRegular u j = c.point)
    (he₀ : edgeOf Y.tri u i k = ι c.oldEdge) (he₁ : edgeOf Y.tri u i j = ι c.fstEdge)
    (he₂ : edgeOf Y.tri u j k = ι c.sndEdge) :
    ∃ c' : Y.Touch, c'.point = c.point ∧ c'.newEdges = ι '' (c.newEdges \ R) ∪ N :=
  let c' : Y.Touch :=
    { tet := u, fst := i, mid := j, snd := k, fst_ne_mid := hij, snd_ne_mid := hkj
      fst_ne_snd := hik
      free := hp ▸ isFree_of_edges hends hY c.free ⟨u, j, hp⟩ hpN
      mem := he₀ ▸ hY ▸ Or.inl (mem_image_of_mem ι ⟨c.mem, h₀⟩) }
  ⟨c', hp, newEdges_eq_image c c' hι hY hN h₀ h₁ h₂ he₀ he₁ he₂⟩

/-- After a bubble at the touched face, with spokes `sa`, `sb` to the ends of the link edge and
`sv` to the free vertex, rerouting at the face with the spokes `sb`, `sv` gives what the bubble
at the first new edge gives after rerouting. -/
theorem newEdges_bubble (c : X.Touch) (c' : Y.Touch) {sa sb sv : Y.tri.Edge}
    (hY : Y.linkEdges = ι '' (X.linkEdges \ {c.oldEdge}) ∪ {sa, sb})
    (hsb : ∀ e, ι e ≠ sb) (hne : sa ≠ sb)
    (he₀ : c'.oldEdge = sb) (he₁ : c'.fstEdge = sv) (he₂ : c'.sndEdge = ι c.sndEdge) :
    c'.newEdges = ι '' (c.newEdges \ {c.fstEdge}) ∪ {sa, sv} := by
  have hc : c.newEdges \ {c.fstEdge} = insert c.sndEdge (X.linkEdges \ {c.oldEdge}) := by
    rw [newEdges, insert_sdiff_self_of_notMem]
    rintro (h | h)
    exacts [c.fstEdge_ne_sndEdge h, c.fstEdge_notMem h.1]
  rw [hc, newEdges, hY, he₀, he₁, he₂, image_insert_eq, union_sdiff_distrib,
    sdiff_singleton_eq_self, pair_comm sa sb, insert_sdiff_self_of_notMem]
  · ext e
    simp only [mem_insert_iff, mem_union, mem_singleton_iff]
    tauto
  · exact hne.symm
  · rintro ⟨e, -, h⟩
    exact hsb e h

end Touch

end SpineCalculus.LinkedTriangulation

end

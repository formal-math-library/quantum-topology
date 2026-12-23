/-
Parts of a net.
-/
import Canon.Lemmas.Skein.SLnCounit.Choice
import Mathlib.Data.Set.Card

/-!
# Parts of a net

A part of a net is a net embedded in it: loops, edges, vertices and end points go injectively to
those of the whole, the end points in their order, and the incidences are kept.  Readings,
drawings and choices of the whole give those of the part.

## Main definitions

* `Skein.SLnCounit.Net.Part`: embeddings of nets.
* `Skein.SLnCounit.Net.Part.pull`, `Skein.SLnCounit.Net.Part.pullDrawing`,
  `Skein.SLnCounit.Net.Part.pullChoice`: restrictions.
* `Skein.SLnCounit.Net.Part.Cover`: two parts make up the whole.

## Main results

* `Skein.SLnCounit.Net.Part.mem_range_of_attach`: a part has all legs of its vertices.
-/

open Set

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ}

/-- An embedding of nets, keeping the incidences and the order of the end points. -/
structure Net.Part (N M : Net n) where
  /-- The loops of the part. -/
  loops : Fin N.loops ↪ Fin M.loops
  /-- The edges of the part. -/
  edges : Fin N.edges ↪ Fin M.edges
  /-- The vertices of the part. -/
  vertices : Fin N.vertices ↪ Fin M.vertices
  /-- The end points of the part, in their order. -/
  ends : Fin N.ends ↪o Fin M.ends
  /-- The incidences agree. -/
  attach_eq : ∀ x, M.attach (edges x.1, x.2) = (N.attach x).map ends vertices

namespace Net.Part

variable {N N' M : Net n} (ι : N.Part M)

/-- An end is at an end point when its image is at the image of the end point. -/
theorem attach_inl_iff (x : Fin N.edges × Bool) (i : Fin N.ends) :
    M.attach (ι.edges x.1, x.2) = .inl (ι.ends i) ↔ N.attach x = .inl i := by
  rw [ι.attach_eq]
  cases N.attach x <;> simp

/-- An end is at a vertex when its image is at the image of the vertex. -/
theorem attach_inr_iff (x : Fin N.edges × Bool) (v : Fin N.vertices) :
    M.attach (ι.edges x.1, x.2) = .inr (ι.vertices v) ↔ N.attach x = .inr v := by
  rw [ι.attach_eq]
  cases N.attach x <;> simp

/-- The end at an end point goes to the end at its image. -/
theorem freeEnd_eq (i : Fin N.ends) :
    M.freeEnd (ι.ends i) = (ι.edges (N.freeEnd i).1, (N.freeEnd i).2) :=
  (M.attach_eq_inl _ _).1 ((ι.attach_inl_iff _ i).2 ((N.attach_eq_inl _ _).2 rfl))

/-- **A part has all legs of its vertices.** -/
theorem mem_range_of_attach [NeZero n] {y : Fin M.edges × Bool} {v : Fin N.vertices}
    (h : M.attach y = .inr (ι.vertices v)) :
    ∃ x, N.attach x = .inr v ∧ (ι.edges x.1, x.2) = y := by
  have hinj : Function.Injective fun x : Fin N.edges × Bool => (ι.edges x.1, x.2) := fun x y e =>
    Prod.ext (ι.edges.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hsub : (fun x : Fin N.edges × Bool => (ι.edges x.1, x.2)) '' N.legs v ⊆
      M.legs (ι.vertices v) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ι.attach_inr_iff x v).2 hx
  obtain ⟨x, hx, rfl⟩ : y ∈ (fun x : Fin N.edges × Bool => (ι.edges x.1, x.2)) '' N.legs v := by
    rw [Set.eq_of_subset_of_ncard_le hsub (le_of_eq ((M.card_legs _).trans
      ((Set.ncard_image_of_injective _ hinj).trans (N.card_legs v)).symm))]
    exact h
  exact ⟨x, hx, rfl⟩

/-- A reading of the whole as one of the part. -/
def pull (γ : Reading M) : Reading N where
  loop i := γ.loop (ι.loops i)
  loopVel i := γ.loopVel (ι.loops i)
  loopFraming i := γ.loopFraming (ι.loops i)
  edge j := γ.edge (ι.edges j)
  edgeVel j := γ.edgeVel (ι.edges j)
  edgeFraming j := γ.edgeFraming (ι.edges j)

/-- A drawing of the whole as one of the part. -/
def pullDrawing (D : Drawing M) : Drawing N where
  loop i := D.loop (ι.loops i)
  loopFraming i := D.loopFraming (ι.loops i)
  edge j := D.edge (ι.edges j)
  edgeFraming j := D.edgeFraming (ι.edges j)

/-- A choice for the whole as one for the part. -/
def pullChoice (C : Choice M) : Choice N where
  up c := C.up (ι.vertices c)
  angle x := C.angle (ι.edges x.1, x.2)

/-- Two parts make up the whole: each of its loops, edges, vertices and end points is in exactly
one of them. -/
structure Cover (ι : N.Part M) (κ : N'.Part M) : Prop where
  /-- Each loop is in exactly one part. -/
  loops : IsCompl (range ι.loops) (range κ.loops)
  /-- Each edge is in exactly one part. -/
  edges : IsCompl (range ι.edges) (range κ.edges)
  /-- Each vertex is in exactly one part. -/
  vertices : IsCompl (range ι.vertices) (range κ.vertices)
  /-- Each end point is in exactly one part. -/
  ends : IsCompl (range ι.ends) (range κ.ends)

end Net.Part

end Skein.SLnCounit

end

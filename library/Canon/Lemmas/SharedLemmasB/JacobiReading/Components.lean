/-
The components of a Jacobi diagram and of its readings.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.Legs
import Canon.Lemmas.SharedLemmasB.JacobiReading.Basic
import Canon.Topology.ThreeManifold.HomologySphere.Vogel
import Canon.Jacobi.Operations

/-!
# Components of readings

A reading of a Jacobi diagram has the components of the diagram.  So the diagrams whose readings are
boundary-connected are those with a leg in each component, and the readings of the connected
diagrams are connected.

## Main statements

* `SharedLemmasB.JacobiReading.isBoundaryConnected_iff`, `SharedLemmasB.JacobiReading.isConnected_iff`:
  the two properties of a diagram and of its readings.
-/

namespace SharedLemmasB.JacobiReading

open Jacobi Jacobi.Diagram

variable {X : TangleSkeleton} {Y : Type} {D : JacobiDiagram X Y} {E : ListedDiagram (Site X Y)}
  {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y}

/-- A chain of half-edges: each is the other end of the edge of the one before it, or it is at the
same trivalent vertex. -/
abbrev Chained (D : JacobiDiagram X Y) :
    JacobiDiagram.HalfEdge X Y → JacobiDiagram.HalfEdge X Y → Prop :=
  Relation.ReflTransGen fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k'

theorem IsPlacement.isInner_inr (hf : IsPlacement E f) (a : E.L) :
    (f (.inr a)).isInner = false := by
  obtain ⟨s, hs⟩ := E.legs_cover a
  obtain ⟨t, ht⟩ := hf.exists_leg hs
  rw [ht, isInner_point]

theorem IsReading.exists_linked (hf : IsPlacement E f) (h : IsReading D E f)
    {x : Jacobi.HalfEdge E.V E.L} {e : JacobiDiagram.HalfEdge X Y} (he : Chained D (f x) e) :
    ∃ y, f y = e ∧ E.graph.Linked (vertexOf x) (vertexOf y) := by
  induction he with
  | refl => exact ⟨x, rfl, .refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain rfl | ⟨v, k, k', hk, rfl⟩ := hbc
    · exact ⟨_, (h.pair y).symm, hy.trans (E.graph.linked_pair y)⟩
    · rcases y with ⟨w, i⟩ | a
      · obtain ⟨n, r, hn⟩ := hf.vertex w
        rw [hn] at hk
        obtain ⟨rfl, rfl⟩ := JacobiDiagram.HalfEdge.inner.inj hk
        exact ⟨.inl (w, k' - r), by rw [hn, sub_add_cancel], hy⟩
      · exact absurd (hk ▸ hf.isInner_inr a) nofun

theorem IsReading.chained (hf : IsPlacement E f) (h : IsReading D E f)
    {x y : Jacobi.HalfEdge E.V E.L} (hxy : E.graph.Linked (vertexOf x) (vertexOf y)) :
    Chained D (f x) (f y) := by
  have hv : ∀ {x y : Jacobi.HalfEdge E.V E.L}, vertexOf x = vertexOf y → Chained D (f x) (f y) := by
    rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) hxy
    · obtain rfl := Sum.inl.inj hxy
      obtain ⟨n, r, hn⟩ := hf.vertex v
      exact .single (.inr ⟨n, _, _, hn i, hn j⟩)
    · exact nomatch hxy
    · exact nomatch hxy
    · obtain rfl := Sum.inr.inj hxy
      exact .refl
  generalize hb : vertexOf y = b at hxy
  induction hxy generalizing y with
  | refl => exact hv hb.symm
  | tail _ hbc ih =>
    obtain ⟨z, hz, hz'⟩ := hbc
    exact ((ih hz).tail (.inl (h.pair z).symm)).trans (hv (hz'.trans hb.symm))

/-- A diagram has a leg in each component exactly when its readings are boundary-connected. -/
theorem isBoundaryConnected_iff (h : Reads D E) : D.IsBoundaryConnected ↔ E.IsBoundaryConnected := by
  obtain ⟨f, hf, hD⟩ := h
  refine ⟨fun h v => ?_, fun h e he => ?_⟩
  · obtain ⟨e, he, hv⟩ := h _ ((hD.mem_ends _).2 ⟨.inl (v, 0), rfl⟩)
    obtain ⟨⟨w, i⟩ | a, rfl, hy⟩ := hD.exists_linked hf hv
    · obtain ⟨n, r, hn⟩ := hf.vertex w
      rw [hn] at he
      exact nomatch he
    · exact ⟨a, hy⟩
  · obtain ⟨⟨v, i⟩ | a, rfl⟩ := (hD.mem_ends e).1 he
    · obtain ⟨a, ha⟩ := h v
      exact ⟨f (.inr a), hf.isInner_inr a, hD.chained hf ha⟩
    · exact ⟨_, hf.isInner_inr a, .refl⟩

/-- A diagram is connected exactly when its readings are. -/
theorem isConnected_iff (h : Reads D E) : D.IsConnected ↔ E.graph.Connected := by
  obtain ⟨f, hf, hD⟩ := h
  refine ⟨fun ⟨⟨e, he⟩, h⟩ => ⟨?_, fun a b => ?_⟩, fun ⟨⟨a⟩, h⟩ => ⟨?_, fun e he e' he' => ?_⟩⟩
  · obtain ⟨x, -⟩ := (hD.mem_ends e).1 he
    exact ⟨vertexOf x⟩
  · obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
    obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
    obtain ⟨z, hz, hxz⟩ := hD.exists_linked hf
      (h _ ((hD.mem_ends _).2 ⟨x, rfl⟩) _ ((hD.mem_ends _).2 ⟨y, rfl⟩))
    rwa [← hf.injective hz]
  · obtain ⟨x, -⟩ := exists_vertexOf_eq a
    exact ⟨f x, (hD.mem_ends _).2 ⟨x, rfl⟩⟩
  · obtain ⟨x, rfl⟩ := (hD.mem_ends e).1 he
    obtain ⟨y, rfl⟩ := (hD.mem_ends e').1 he'
    exact hD.chained hf (h _ _)

end SharedLemmasB.JacobiReading

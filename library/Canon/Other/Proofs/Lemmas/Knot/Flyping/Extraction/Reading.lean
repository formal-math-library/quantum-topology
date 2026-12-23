import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsDrawing
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsPosition
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.PositionExcess

/-!
# The reading of a transverse surface in a frame

A surface transverse to the cells of a frame, with a trace along the link, is read as a state:
its endpoints and letters are those of the trace, its events the hanging points on the vertical
arcs in their order, and its chords follow the paths of the graph in the faces. The state has one
component and excess at least the Euler characteristic of the surface plus half the number of its
endpoints, less one.

## Main definitions

* `Canon.Flyping.FrameCells.Reading`

## Main results

* `Canon.Flyping.FrameCells.IsTransverse.nonempty_reading`
* `Canon.Flyping.FrameCells.Reading.isNonCrossing`
* `Canon.Flyping.FrameCells.Reading.eulerChar_add_le`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T : Finset (Finset E)}

open Classical in
/-- A state read off a transverse surface. -/
structure Reading (S : FrameCells F E) (T : Finset (Finset E)) where
  /-- The refinement of the surface. -/
  refined : Finset (Finset E)
  /-- The state. -/
  state : State F
  /-- The trace with the endpoints and letters of the state. -/
  linkTrace : S.Trace T state.toMarks
  /-- The surface in position. -/
  position : state.toMarks.Position E
  isCut : S.IsCut T refined
  triangles_eq : position.triangles = refined
  graph_eq : position.graph = S.cutGraph refined
  side_eq : ∀ s ∈ refined, ∀ z ∈ openFace s, position.side s = decide (S.parity z = 0)
  node_end : ∀ p, position.node (.inl (.inl p)) = linkTrace.rim p.1 (linkTrace.endPlace p)
  node_letter : ∀ l, position.node (.inr l) = linkTrace.rim l.1 (linkTrace.letterPlace l)
  mem_axisPoints_iff : ∀ c b, ∀ x, x ∈ S.axisPoints refined c ↔
    ∃ j, position.node (.inl (.inr ⟨(c, b), j⟩)) = x
  axisPlace_mono : ∀ k : C × Bool, StrictMono fun j : Fin (state.numEvents k.1) =>
    S.axisPlace k.1 (position.node (.inl (.inr ⟨k, j⟩)))
  white_eq : ∀ k, position.white k = (S.whiteEdges refined k).filter (· ∈ S.hanging refined)
  black_eq : ∀ k, position.black k = (S.blackEdges refined k).filter (· ∈ S.hanging refined)
  face_linked : ∀ p, Relation.ReflTransGen (EdgeLinked (position.white (state.faceCorner p)))
    (position.node (.inl p)) (position.node (.inl (state.faceMate p)))
  hole_linked : ∀ p, Relation.ReflTransGen (EdgeLinked (position.black (state.holeCorner p)))
    (position.node (state.holeTop p)) (position.node (state.holeTop (state.holeMate p)))

namespace Reading

/-- A state read off a surface has no bands. -/
theorem band_eq (Q : S.Reading T) (c : C) : Q.state.band c = false := Q.linkTrace.band_eq c

/-- **The chords of a reading do not cross.** -/
theorem isNonCrossing [Finite C] (Q : S.Reading T) (hred : F.IsReduced) :
    Q.state.IsNonCrossing :=
  Q.isCut.isNonCrossing hred Q.linkTrace Q.position Q.graph_eq Q.white_eq Q.black_eq Q.node_end
    Q.node_letter (fun v => (Q.mem_axisPoints_iff v.1.1 v.1.2 _).2 ⟨v.2, rfl⟩) Q.axisPlace_mono
    Q.face_linked Q.hole_linked

/-- **The excess of a reading.** -/
theorem eulerChar_add_le [Finite C] (Q : S.Reading T) (hred : F.IsReduced) {k : ℕ}
    (hk : 2 * k ≤ Nat.card Q.state.Endpoint) : eulerChar T + k ≤ Q.state.excess + 1 := by
  have hX := Q.state.eulerChar_add_le_excess_of_position Q.position Q.face_linked Q.hole_linked hk
  rw [Q.triangles_eq, Q.isCut.refinement.eulerChar_eq,
    Q.state.numComponents_eq_one_of_position hred Q.position Q.face_linked Q.hole_linked] at hX
  exact_mod_cast hX

end Reading

open Classical in
/-- **A transverse surface can be read.** Traces are needed for every number of events. -/
theorem IsTransverse.nonempty_reading (hred : F.IsReduced) (h : S.IsTransverse T)
    (n : C × Bool → ℕ)
    (hTr : ∀ M : Marks F, (∀ c, M.band c = false) → M.numEnds = n → Nonempty (S.Trace T M)) :
    ∃ Q : S.Reading T, Q.state.numEnds = n := by
  obtain ⟨R, hR⟩ := h.exists_isCut
  let M : Marks F :=
    { band := fun _ => false
      numEnds := n
      numEvents := fun c => (S.axisPoints R c).card
      numEvents_eq_zero := fun _ h => absurd h Bool.false_ne_true }
  obtain ⟨Tr⟩ := hTr M (fun _ => rfl) rfl
  obtain ⟨side, hside, hpar⟩ := hR.exists_sided
  obtain ⟨ev, hrange, hmono, hev⟩ := S.exists_eventPoint (R := R) M fun _ => rfl
  let node : M.TopPoint → E := Sum.elim
    (Sum.elim (fun p => Tr.rim p.1 (Tr.endPlace p)) fun v => ev v.1.1 v.2)
    fun l => Tr.rim l.1 (Tr.letterPlace l)
  obtain ⟨P, hT, hG, hs, hnode, hwhite, hblack⟩ := hR.exists_position_of_trace hred Tr hrange hev
    hside hpar (node := node) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨fm, hfm, hfne, hfsame⟩ := P.exists_faceMate hred
  obtain ⟨hm, hhm, hhne, hhsame⟩ := P.exists_holeMate hred
  let St : State F :=
    { toMarks := M
      faceMate := fm
      faceMate_mate := hfm
      faceMate_ne := hfne
      faceMate_same := fun p => (hfsame p).1
      holeMate := hm
      holeMate_mate := hhm
      holeMate_ne := hhne
      holeMate_same := fun p => (hhsame p).1 }
  exact ⟨{ refined := R
           state := St
           linkTrace := Tr
           position := P
           isCut := hR
           triangles_eq := hT
           graph_eq := hG
           side_eq := fun s hs' z hz => hs ▸ hpar s hs' z hz
           node_end := fun p => congrFun hnode _
           node_letter := fun l => congrFun hnode _
           mem_axisPoints_iff := fun c b x => by simp only [hnode]; exact hrange c x
           axisPlace_mono := fun k => by simp only [hnode]; exact hmono k.1
           white_eq := hwhite
           black_eq := hblack
           face_linked := fun p => (hfsame p).2
           hole_linked := fun p => (hhsame p).2 }, rfl⟩

end Canon.Flyping.FrameCells

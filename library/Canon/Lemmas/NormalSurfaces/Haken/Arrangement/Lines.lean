/-
The crossing curves of a naming.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Patches

/-!
# Crossing curves

A trace goes on across each side of its flag that it crosses.  The classes under these steps are
the trace curves, and with the twins the crossing curves.

## Main definitions

* `NormalSurfaces.Haken.traceHeight`: a trace read across the change of the face.
* `NormalSurfaces.Haken.Naming.TraceStep`: a trace across a side.
* `NormalSurfaces.Haken.Naming.twin`: the other trace of the curve.
* `NormalSurfaces.Haken.Naming.traceSetoid`, `Naming.curveSetoid`: the curves.

## Main results

* `NormalSurfaces.Haken.Naming.TraceStep.isTrace`: steps lead to traces.
* `NormalSurfaces.Haken.Naming.isTrace_twin`, `Naming.twin_twin`: the twin is an involution of
  the traces.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The trace between `h` and `h + 1` at `φ`, read from the corner of `φ.sideFlip`. -/
def traceHeight (φ : CellFlag x) (Y h : ℕ) : ℕ :=
  if φ.sideFlip.corner = φ.corner then h else 2 * Y - (h + 1)

/-- The trace `h` of `φ` crosses the side between the names `a` and `b`. -/
def CrossesSide (φ : CellFlag x) (a b : CellFlag x → Bool) (h : ℕ) : Prop :=
  ¬ (h < flagHeight a φ ↔ h < flagHeight b φ)

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The trace `q` is the trace `p` seen across one of the three sides. -/
def TraceStep (p q : CellFlag x × ℕ) : Prop :=
  (CrossesSide p.1 N.piece N.arc p.2 ∧ q = (p.1.endFlip, p.2)) ∨
    (CrossesSide p.1 N.piece N.point p.2 ∧
      q = (p.1.sideFlip, traceHeight p.1 (N.total p.1) p.2)) ∨
    (CrossesSide p.1 N.arc N.point p.2 ∧ q = (g.sheetFlip hx p.1, p.2))

variable {N}

/-- A number that crosses a side is a trace. -/
theorem isTrace_of_crossesSide {φ : CellFlag x} {a b : Fin 3} {h : ℕ}
    (hc : CrossesSide φ (N.names a) (N.names b) h) : N.IsTrace φ h :=
  (N.isTrace_iff φ h).2 ⟨a, b, hc⟩

/-- **Steps lead from traces to traces.** -/
theorem TraceStep.isTrace {p q : CellFlag x × ℕ} (h : N.TraceStep p q) :
    N.IsTrace p.1 p.2 ∧ N.IsTrace q.1 q.2 := by
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · refine ⟨isTrace_of_crossesSide (a := 0) (b := 1) hc,
      isTrace_of_crossesSide (a := 0) (b := 1) ?_⟩
    show CrossesSide p.1.endFlip N.piece N.arc p.2
    simpa only [CrossesSide, N.flagHeight_piece_endFlip] using hc
  · refine ⟨isTrace_of_crossesSide (a := 0) (b := 2) hc,
      isTrace_of_crossesSide (a := 0) (b := 2) ?_⟩
    show CrossesSide p.1.sideFlip N.piece N.point (traceHeight p.1 (N.total p.1) p.2)
    have hP : flagHeight N.piece p.1 ≤ 2 * N.total p.1 := N.flagHeight_le 0 p.1
    have hQ : flagHeight N.point p.1 ≤ 2 * N.total p.1 := N.flagHeight_le 2 p.1
    simp only [CrossesSide, N.flagHeight_piece_sideFlip, sideHeight, traceHeight] at hc ⊢
    split_ifs <;> omega
  · refine ⟨isTrace_of_crossesSide (a := 1) (b := 2) hc,
      isTrace_of_crossesSide (a := 1) (b := 2) ?_⟩
    show CrossesSide (g.sheetFlip hx p.1) N.arc N.point p.2
    simpa only [CrossesSide, N.flagHeight_arc_sheetFlip] using hc

variable (N)

open scoped Classical in
/-- The other trace of the crossing curve of a trace. -/
noncomputable def twin (p : CellFlag x × ℕ) : CellFlag x × ℕ :=
  if p.2 % 2 = 0 then
    if h : p.1.index + 1 < edgeCount x p.1.edge then N.upperTwin p.1 (p.2 / 2) h else p
  else (lowerFlag p.1, p.2 - 1)

/-- The twin of an even trace is above. -/
theorem twin_even {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c)) :
    N.twin (φ, 2 * c) = N.upperTwin φ c (N.index_add_one_lt ht) := by
  rw [twin, if_pos (by simp), dif_pos (N.index_add_one_lt ht)]
  congr 1
  simp

/-- The twin of an odd trace is below. -/
theorem twin_odd (φ : CellFlag x) (c : ℕ) : N.twin (φ, 2 * c + 1) = (lowerFlag φ, 2 * c) := by
  rw [twin, if_neg (by simp)]
  simp

/-- The twin of a trace is a trace. -/
theorem isTrace_twin {p : CellFlag x × ℕ} (ht : N.IsTrace p.1 p.2) :
    N.IsTrace (N.twin p).1 (N.twin p).2 := by
  obtain ⟨φ, h⟩ := p
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · rw [N.twin_even ht]
    exact N.isTrace_upperTwin ht
  · rw [N.twin_odd]
    exact N.isTrace_lowerFlag ht

/-- The edge totals agree at a flag and at the one read from the other end. -/
theorem total_mk_reverse (φ : CellFlag x) {i : ℕ}
    (hi : i < arcSum x (φ.tetrahedron, φ.face) φ.far) :
    N.total ⟨φ.tetrahedron, φ.face, φ.far, φ.corner, i, φ.face_ne_far, φ.face_ne_corner,
      φ.corner_ne_far.symm, hi⟩ = N.total φ := by
  have hw : edgeCount x φ.edge.reverse = edgeCount x φ.edge := edgeCount_reverse x φ.edge
  unfold total
  show Nat.count (fun j => edgeStack N.point φ.edge.reverse φ.face φ.face_ne_far φ.face_ne_corner j
    = true) (edgeCount x φ.edge.reverse) = _
  rw [hw, count_congr (v := reverseStack (edgeStack N.point φ.edge φ.face φ.face_ne_corner
    φ.face_ne_far) (edgeCount x φ.edge))
    fun j hj => edgeStack_reverse _ φ.edge φ.face φ.face_ne_corner φ.face_ne_far hj]
  have h := count_reverseStack (u := edgeStack N.point φ.edge φ.face φ.face_ne_corner
    φ.face_ne_far) (le_refl (edgeCount x φ.edge))
  rw [Nat.sub_self, Nat.count_zero, add_zero] at h
  exact h

/-- Going up twice from the two ends of an edge gives the flag again. -/
theorem upperFlag_reverse (φ : CellFlag x)
    (hi : oppositeIndex (edgeCount x φ.edge) (φ.index + 1) <
      arcSum x (φ.tetrahedron, φ.face) φ.far)
    (hlt : φ.index + 1 < edgeCount x φ.edge) (h) :
    upperFlag ⟨φ.tetrahedron, φ.face, φ.far, φ.corner,
      oppositeIndex (edgeCount x φ.edge) (φ.index + 1), φ.face_ne_far, φ.face_ne_corner,
      φ.corner_ne_far.symm, hi⟩ h = φ := by
  have hj : oppositeIndex (edgeCount x φ.edge) (φ.index + 1) + 1 =
      oppositeIndex (edgeCount x φ.edge) φ.index := by
    unfold oppositeIndex
    omega
  refine Eq.trans ?_ ((flagAt_reverse φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index
    φ.index_lt_edgeCount).trans φ.flagAt_edge)
  unfold upperFlag
  congr 1

/-- **The twin of the twin is the trace.** -/
theorem twin_twin {p : CellFlag x × ℕ} (ht : N.IsTrace p.1 p.2) : N.twin (N.twin p) = p := by
  obtain ⟨φ, h⟩ := p
  dsimp only at ht
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · have hlt := N.index_add_one_lt ht
    have hT : c < N.total φ := by
      obtain ⟨-, s, hs⟩ := ht
      have := N.flagHeight_le s φ
      omega
    have htw := N.isTrace_upperTwin ht
    rw [N.twin_even ht]
    unfold upperTwin at htw ⊢
    rcases upperFlag_cases φ hlt with ⟨h', e, hc⟩ | ⟨hc, h', e⟩
    · simp only [if_pos hc, e, N.twin_odd]
      rfl
    · simp only [if_neg hc, e] at htw ⊢
      rw [N.twin_even htw]
      unfold upperTwin
      refine Prod.ext (upperFlag_reverse φ h' hlt (N.index_add_one_lt htw)) ?_
      have hsum : edgeCount x φ.edge = arcSum x (φ.tetrahedron, φ.face) φ.corner +
          arcSum x (φ.tetrahedron, φ.face) φ.far :=
        edgeCount_eq x φ.edge φ.face_ne_corner φ.face_ne_far
      have hi := φ.index_lt
      have hn : ¬ oppositeIndex (edgeCount x φ.edge) (φ.index + 1) + 1 <
          arcSum x (φ.tetrahedron, φ.face) φ.far := by
        unfold oppositeIndex
        omega
      simp only [if_neg hn, N.total_mk_reverse]
      omega
  · have hpos := N.index_pos ht
    have ht' := N.isTrace_lowerFlag ht
    rw [N.twin_odd, N.twin_even ht', upperTwin]
    have hs : (lowerFlag φ).index + 1 = φ.index := Nat.succ_pred_eq_of_pos hpos
    have hlt : φ.index < arcSum x (φ.tetrahedron, φ.face) φ.corner := φ.index_lt
    refine Prod.ext ?_ ?_
    · show upperFlag (lowerFlag φ) (N.index_add_one_lt ht') = φ
      conv_rhs => rw [← φ.flagAt_edge]
      unfold upperFlag
      congr 1
    · show (if (lowerFlag φ).index + 1 < _ then _ else _) = _
      exact if_pos (hs.symm ▸ hlt)

/-- The trace curves. -/
def traceSetoid : Setoid (CellFlag x × ℕ) :=
  Relation.EqvGen.setoid N.TraceStep

/-- The crossing curves. -/
def curveSetoid : Setoid (CellFlag x × ℕ) :=
  Relation.EqvGen.setoid fun p q => N.TraceStep p q ∨ (N.IsTrace p.1 p.2 ∧ q = N.twin p)

end Naming

end NormalSurfaces.Haken

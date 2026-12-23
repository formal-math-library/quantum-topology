/-
The regions into which crossing curves divide the flags of normal coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Naming

/-!
# Traces of crossing curves on the flags

Under a naming a flag has three heights, one for its piece, its arc and its point.  A trace runs
in it between two neighbouring numbers from the least to the greatest of them, and these numbers
are the regions into which the traces divide it; the odd regions belong to the first summand.  A
crossing curve has two traces on neighbouring sheets of an edge of a face: they are twins.  An even
trace has the first summand on the side of the larger heights and its twin above, an odd one on the
side of the smaller heights and its twin below.

## Main definitions

* `NormalSurfaces.Haken.Naming.total`: the number of named points on the edge of a flag.
* `NormalSurfaces.Haken.sideHeight`: a height read across the change of the face.
* `NormalSurfaces.Haken.Naming.IsRegion`, `Naming.IsTrace`: regions and traces in a flag.
* `NormalSurfaces.Haken.Naming.upperTwin`, `Naming.lowerFlag`: the other trace of the crossing
  curve.

## Main results

* `NormalSurfaces.Haken.Naming.isTrace_iff`: a trace crosses a side.
* `NormalSurfaces.Haken.Naming.isTrace_upperTwin`, `Naming.isTrace_lowerFlag`: twins.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The height `h` at the flag `φ`, read from the corner of `φ.sideFlip`; `Y` is the number of
named points of the edge. -/
def sideHeight (φ : CellFlag x) (Y h : ℕ) : ℕ :=
  if φ.sideFlip.corner = φ.corner then h else 2 * Y - h

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The names at a flag of its piece, its arc and its point. -/
def names : Fin 3 → CellFlag x → Bool := ![N.piece, N.arc, N.point]

/-- The number of named points on the edge of a flag. -/
def total (φ : CellFlag x) : ℕ :=
  Nat.count (fun i => edgeStack N.point φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
    (edgeCount x φ.edge)

/-- The three names give the edge of a flag one total. -/
theorem count_names (s : Fin 3) (φ : CellFlag x) :
    Nat.count (fun i => edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
      (edgeCount x φ.edge) = N.total φ := by
  fin_cases s
  · exact (N.count_edgeStack_piece _ _ _ _).trans (N.balance_edge _ _ _ _)
  · exact N.balance_edge _ _ _ _
  · rfl

/-- The regions in a flag: the numbers from the least to the greatest height. -/
def IsRegion (φ : CellFlag x) (h : ℕ) : Prop :=
  (∃ s, flagHeight (N.names s) φ ≤ h) ∧ ∃ s, h ≤ flagHeight (N.names s) φ

/-- A trace runs in the flag between the regions `h` and `h + 1`. -/
def IsTrace (φ : CellFlag x) (h : ℕ) : Prop :=
  (∃ s, flagHeight (N.names s) φ ≤ h) ∧ ∃ s, h < flagHeight (N.names s) φ

variable {N}

/-- Both numbers of a trace are regions. -/
theorem IsTrace.isRegion {φ : CellFlag x} {h : ℕ} (ht : N.IsTrace φ h) :
    N.IsRegion φ h ∧ N.IsRegion φ (h + 1) := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := ht
  exact ⟨⟨⟨s, hs⟩, t, ht.le⟩, ⟨⟨s, hs.trans h.le_succ⟩, t, ht⟩⟩

variable (N)

/-- A trace separates two of the corners of its flag. -/
theorem isTrace_iff (φ : CellFlag x) (h : ℕ) :
    N.IsTrace φ h ↔
      ∃ s t, ¬ (h < flagHeight (N.names s) φ ↔ h < flagHeight (N.names t) φ) := by
  constructor
  · rintro ⟨⟨s, hs⟩, t, ht⟩
    exact ⟨s, t, by omega⟩
  · rintro ⟨s, t, hst⟩
    rcases lt_or_ge h (flagHeight (N.names s) φ) with hs | hs
    · exact ⟨⟨t, by omega⟩, s, hs⟩
    · exact ⟨⟨s, hs⟩, t, by omega⟩

/-- The piece and the arc see a flag and its other end alike. -/
theorem flagHeight_piece_endFlip (φ : CellFlag x) :
    flagHeight N.piece φ.endFlip = flagHeight N.piece φ ∧
      flagHeight N.arc φ.endFlip = flagHeight N.arc φ :=
  ⟨flagHeight_endFlip _ N.piece_endFlip φ, flagHeight_endFlip _ N.arc_endFlip φ⟩

/-- The arc and the point see a flag and its other side alike. -/
theorem flagHeight_arc_sheetFlip (φ : CellFlag x) :
    flagHeight N.arc (g.sheetFlip hx φ) = flagHeight N.arc φ ∧
      flagHeight N.point (g.sheetFlip hx φ) = flagHeight N.point φ :=
  ⟨flagHeight_sheetFlip _ g hx N.arc_sheetFlip φ, flagHeight_sheetFlip _ g hx N.point_sheetFlip φ⟩

/-- The piece and the point see a flag and its other face alike, up to the reversal of the edge. -/
theorem flagHeight_piece_sideFlip (φ : CellFlag x) :
    flagHeight N.piece φ.sideFlip = sideHeight φ (N.total φ) (flagHeight N.piece φ) ∧
      flagHeight N.point φ.sideFlip = sideHeight φ (N.total φ) (flagHeight N.point φ) := by
  have key : ∀ s : Fin 3, (∀ ψ, N.names s ψ.sideFlip = N.names s ψ) →
      flagHeight (N.names s) φ.sideFlip =
        sideHeight φ (N.total φ) (flagHeight (N.names s) φ) := fun s hs => by
    rcases flagHeight_sideFlip (N.names s) hs φ with ⟨hc, h⟩ | ⟨hc, h⟩
    · rw [sideHeight, if_pos hc, h]
    · rw [sideHeight, if_neg (hc ▸ φ.corner_ne_far.symm), ← h.trans (congrArg (2 * ·)
        (N.count_names s φ))]
      omega
  exact ⟨key 0 N.piece_sideFlip, key 2 N.point_sideFlip⟩

/-- The flag above `φ` in its face, on the same edge. -/
def upperFlag (φ : CellFlag x) (h : φ.index + 1 < edgeCount x φ.edge) : CellFlag x :=
  flagAt x φ.edge φ.face φ.face_ne_corner φ.face_ne_far (φ.index + 1) h

/-- The sheet above an even trace exists. -/
theorem index_add_one_lt {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c)) :
    φ.index + 1 < edgeCount x φ.edge := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := ht
  have hlt := φ.index_lt_edgeCount
  by_contra hn
  have hn' : φ.index + 1 = edgeCount x φ.edge := by omega
  rw [flagHeight, two_mul_lt_stackHeight_iff, hn', N.count_names] at ht
  exact absurd ((two_mul_lt_stackHeight_iff).2 (by rwa [hn', N.count_names])) (not_lt.2 hs)

/-- The sheet below an odd trace exists. -/
theorem index_pos {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c + 1)) : 0 < φ.index := by
  obtain ⟨-, t, ht⟩ := ht
  rw [flagHeight, two_mul_succ_lt_stackHeight_iff] at ht
  by_contra hn
  rw [show φ.index = 0 by omega, Nat.count_zero] at ht
  exact Nat.not_lt_zero _ ht

/-- The flag below `φ`: the arc one nearer to its corner. -/
def lowerFlag (φ : CellFlag x) : CellFlag x :=
  ⟨φ.tetrahedron, φ.face, φ.corner, φ.far, φ.index - 1, φ.face_ne_corner, φ.face_ne_far,
    φ.corner_ne_far, lt_of_le_of_lt (Nat.sub_le _ _) φ.index_lt⟩

/-- The trace above an even trace at the same curve. -/
def upperTwin (φ : CellFlag x) (c : ℕ) (h : φ.index + 1 < edgeCount x φ.edge) :
    CellFlag x × ℕ :=
  (upperFlag φ h, if φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner then 2 * c + 1
    else 2 * (N.total φ - c - 1))

/-- Either the flag above keeps the corner, or it is counted from the other end. -/
theorem upperFlag_cases (φ : CellFlag x) (h : φ.index + 1 < edgeCount x φ.edge) :
    (∃ h', upperFlag φ h = ⟨φ.tetrahedron, φ.face, φ.corner, φ.far, φ.index + 1,
        φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far, h'⟩ ∧
        φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner) ∨
      (¬ φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner ∧
        ∃ h', upperFlag φ h = ⟨φ.tetrahedron, φ.face, φ.far, φ.corner,
          oppositeIndex (edgeCount x φ.edge) (φ.index + 1), φ.face_ne_far, φ.face_ne_corner,
          φ.corner_ne_far.symm, h'⟩) := by
  by_cases hc : φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner
  · exact Or.inl ⟨hc, flagAt_of_lt φ.edge φ.face _ _ _ h hc, hc⟩
  · obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge φ.face φ.face_ne_corner φ.face_ne_far _ h hc
    exact Or.inr ⟨hc, h', e⟩

/-- The heights of the flag above, read from the edge of `φ`. -/
theorem flagHeight_upperFlag (s : Fin 3) (φ : CellFlag x) (h : φ.index + 1 < edgeCount x φ.edge)
    (v : ℕ) (hv : v = stackHeight
      (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1)) :
    flagHeight (N.names s) (upperFlag φ h) =
      if φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner then v else 2 * N.total φ - v := by
  subst hv
  rcases upperFlag_cases φ h with ⟨h', e, hc⟩ | ⟨hc, h', e⟩
  · rw [e, if_pos hc]
    rfl
  · rw [e, if_neg hc]
    show stackHeight (edgeStack (N.names s) φ.edge.reverse φ.face φ.face_ne_far φ.face_ne_corner)
      (oppositeIndex (edgeCount x φ.edge) (φ.index + 1)) = _
    have hop := oppositeIndex_lt h
    rw [stackHeight_congr (u := edgeStack (N.names s) φ.edge.reverse φ.face φ.face_ne_far
          φ.face_ne_corner) (v := reverseStack (edgeStack (N.names s) φ.edge φ.face
          φ.face_ne_corner φ.face_ne_far) (edgeCount x φ.edge))
        fun i hi => edgeStack_reverse _ φ.edge φ.face φ.face_ne_corner φ.face_ne_far
          (lt_of_le_of_lt hi hop.1)]
    have hrev := stackHeight_reverseStack
      (u := edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) hop.1
    rw [N.count_names, show edgeCount x φ.edge - 1 - oppositeIndex (edgeCount x φ.edge)
      (φ.index + 1) = φ.index + 1 by unfold oppositeIndex; omega] at hrev
    omega

/-- **An even trace goes on above.** -/
theorem isTrace_upperTwin {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c)) :
    N.IsTrace (N.upperTwin φ c (N.index_add_one_lt ht)).1
      (N.upperTwin φ c (N.index_add_one_lt ht)).2 := by
  have h := N.index_add_one_lt ht
  have hs : ∀ s, stackHeight
      (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) ≤
        2 * N.total φ := fun s => by
    have h1 := Nat.count_monotone
      (fun i => edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
      (show φ.index + 1 + 1 ≤ edgeCount x φ.edge by omega)
    have h2 := Nat.count_monotone
      (fun i => edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true) h.le
    rw [N.count_names] at h1 h2
    unfold stackHeight
    omega
  have key : ∀ s, 2 * c < flagHeight (N.names s) φ ↔ 2 * c + 1 < stackHeight
      (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) :=
    fun s => two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
  obtain ⟨⟨s, h₁⟩, t, h₂⟩ := ht
  rw [isTrace_iff]
  refine ⟨s, t, ?_⟩
  have ks : ¬ 2 * c + 1 < stackHeight
      (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) :=
    fun hv => absurd ((key s).2 hv) (not_lt.2 h₁)
  have kt := (key t).1 h₂
  have bs := hs s
  have bt := hs t
  have os := odd_stackHeight_iff
    (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1)
  simp only [upperTwin, N.flagHeight_upperFlag _ φ h _ rfl]
  split_ifs <;> omega

/-- **An odd trace goes on below**, at the same corner. -/
theorem isTrace_lowerFlag {φ : CellFlag x} {c : ℕ} (ht : N.IsTrace φ (2 * c + 1)) :
    N.IsTrace (lowerFlag φ) (2 * c) := by
  have hpos := N.index_pos ht
  have key : ∀ s, 2 * c + 1 < flagHeight (N.names s) φ ↔
      2 * c < flagHeight (N.names s) (lowerFlag φ) := fun s => by
    refine two_mul_succ_lt_stackHeight_iff.trans (Iff.trans ?_ two_mul_lt_stackHeight_iff.symm)
    rw [show (lowerFlag φ).index + 1 = φ.index from Nat.succ_pred_eq_of_pos hpos]
    rfl
  obtain ⟨⟨s, h₁⟩, t, h₂⟩ := ht
  exact ⟨⟨s, not_lt.1 fun h => absurd ((key s).2 h) (not_lt.2 h₁)⟩, t, (key t).1 h₂⟩

end Naming

end NormalSurfaces.Haken

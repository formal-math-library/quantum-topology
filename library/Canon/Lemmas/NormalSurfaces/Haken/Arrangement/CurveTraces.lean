/-
The two traces of a crossing curve.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Cells
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Lines

/-!
# The two traces of a curve

A crossing at a gap of a column has one trace on the sheet below and one on the sheet above, and
they are twins.  Steps of traces keep this, so a curve has at most two trace curves.  Beside a
trace lie two regions, one of each summand, and their cells towards the twin are the middle cells
of the curve; straight ahead they are exchanged.

## Main definitions

* `NormalSurfaces.Haken.Naming.columnTrace`: a trace in a column, on its flag.
* `NormalSurfaces.Haken.traceSide`, `NormalSurfaces.Haken.middleNode`: the regions beside a trace
  and their middle cells.

## Main results

* `NormalSurfaces.Haken.Naming.TraceStep.twin`: steps commute with twins.
* `NormalSurfaces.Haken.Naming.twin_traceSetoid`: twins of one trace curve are one trace curve.
* `NormalSurfaces.Haken.Naming.traceSetoid_or_of_curve`: a curve has two trace curves at most.
* `NormalSurfaces.Haken.Naming.patchSetoid_traceSide`: the patches beside a trace curve.
* `NormalSurfaces.Haken.Naming.middleNode_twin`: the middle cells are those of the twin.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The region beside the trace `p` on the side of the first summand, for `true`, or of the
second, for `false`. -/
def traceSide (p : CellFlag x × ℕ) (j : Bool) : CellFlag x × ℕ :=
  (p.1, if decide (p.2 % 2 = 1) = j then p.2 else p.2 + 1)

/-- The cell towards the twin beside a side of a trace. -/
def middleNode (p : CellFlag x × ℕ) (j : Bool) : Column τ × ℕ × ℕ :=
  sideNode (traceSide p j) (decide (p.2 % 2 = 0))

/-- The number of the middle cell beside a side of the trace `h` on the sheet `k`. -/
def middleNumber (k h : ℕ) (j : Bool) : ℕ × ℕ :=
  if h % 2 = 0 then (k + 1, if j then h / 2 + 1 else h / 2)
  else (k, if j then h / 2 else h / 2 + 1)

/-- The middle cell in the column of the flag. -/
theorem middleNode_mk (p : CellFlag x × ℕ) (j : Bool) :
    middleNode p j = (flagColumn p.1, middleNumber p.1.index p.2 j) := by
  refine Prod.ext rfl ?_
  cases j <;> rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;>
    simp [middleNode, sideNode, traceSide, middleNumber, h] <;> omega

/-- The summand of a side of a trace. -/
theorem odd_traceSide (p : CellFlag x × ℕ) (j : Bool) :
    Odd (traceSide p j).2 ↔ j = true := by
  have h := Nat.mod_two_eq_zero_or_one p.2
  rw [Nat.odd_iff]
  cases j <;> rcases h with h | h <;> simp [traceSide, h] <;> omega

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The trace between `h` and `h + 1` on the sheet `k` of a column, on its flag. -/
def columnTrace (C : Column τ) (k : ℕ) (hk : k < edgeCount x C.edge) (h : ℕ) : CellFlag x × ℕ :=
  (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk,
    if k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then h
    else 2 * N.columnTotal C - (h + 1))

/-- A trace of a flag is a trace of its column. -/
theorem columnTrace_flagColumn (φ : CellFlag x) (h : ℕ) :
    N.columnTrace (flagColumn φ) φ.index φ.index_lt_edgeCount h = (φ, h) :=
  Prod.ext φ.flagAt_edge (if_pos φ.index_lt)

/-- A trace read from the other end. -/
theorem columnTrace_reverse {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hk' : oppositeIndex (edgeCount x C.edge) k < edgeCount x C.reverse.edge)
    (hh : h < 2 * N.columnTotal C) :
    N.columnTrace C.reverse (oppositeIndex (edgeCount x C.edge) k) hk'
      (2 * N.columnTotal C - (h + 1)) = N.columnTrace C k hk h := by
  refine Prod.ext (flagAt_reverse C.edge C.face C.face_ne_fst C.face_ne_snd k hk) ?_
  have hn := edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd
  simp only [columnTrace, columnTotal_reverse]
  show (if oppositeIndex (edgeCount x C.edge) k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.2
    then _ else _) = _
  unfold oppositeIndex
  split_ifs <;> omega

/-- A trace in the other face at the edge. -/
theorem columnTrace_side {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hh : h < 2 * N.columnTotal C) :
    N.columnTrace C.side k hk h = ((N.columnTrace C k hk h).1.sideFlip,
      traceHeight (N.columnTrace C k hk h).1 (N.total (N.columnTrace C k hk h).1)
        (N.columnTrace C k hk h).2) := by
  have hflip := sideFlip_flagAt (x := x) C.edge C.face C.face_ne_fst C.face_ne_snd k hk
  refine Prod.ext hflip.symm ?_
  have hc₂ : (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk).sideFlip.corner = _ :=
    (congrArg CellFlag.corner hflip).trans (corner_flagAt C.side hk)
  unfold traceHeight columnTrace
  rw [N.columnTotal_side, (N.flagHeight_flagAt C 2 hk).2, hc₂, corner_flagAt C hk]
  dsimp only
  rw [show C.side.edge = C.edge from rfl]
  generalize arcSum x (C.edge.1.1, C.side.face) C.edge.1.2.1 = α₂
  generalize arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 = α₁
  generalize N.columnTotal C = T at hh
  have key : ∀ v, 2 * T - (v + 1) = 2 * T - 1 - v := fun v => by omega
  rw [key h, key (if k < α₁ then h else 2 * T - 1 - h)]
  refine ite_eq_sideHeight (P := k < α₁) (Q := k < α₂) C.edge.2 (M := 2 * T - 1) (h := h) ?_
  omega

/-- A trace in the tetrahedron on the other side. -/
theorem columnTrace_sheet {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hk' : k < edgeCount x (C.sheet g).edge) :
    N.columnTrace (C.sheet g) k hk' h =
      (g.sheetFlip hx (N.columnTrace C k hk h).1, (N.columnTrace C k hk h).2) := by
  refine Prod.ext (sheetFlip_flagAt hx C hk hk').symm ?_
  unfold columnTrace
  rw [N.columnTotal_sheet, hx (C.edge.1.1, C.face) C.edge.1.2.1]
  rfl

/-- A trace at the other end of an arc. -/
theorem columnTrace_otherEnd {C : Column τ} {k h : ℕ}
    (hk : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) (hk' : k < edgeCount x C.edge) :
    N.columnTrace C.otherEnd k (lt_edgeCount_otherEnd hk) h =
      ((N.columnTrace C k hk' h).1.endFlip, (N.columnTrace C k hk' h).2) := by
  refine Prod.ext ?_ ?_
  · show flagAt x C.otherEnd.edge C.otherEnd.face C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd k
        (lt_edgeCount_otherEnd hk) =
      (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk').endFlip
    rw [flagAt_of_lt C.otherEnd.edge C.otherEnd.face _ _ k (lt_edgeCount_otherEnd hk) hk,
      flagAt_of_lt C.edge C.face _ _ k hk' hk]
    rfl
  · exact (if_pos (show k < arcSum x (C.otherEnd.edge.1.1, C.otherEnd.face) C.otherEnd.edge.1.2.1
      from hk)).trans (if_pos hk).symm

/-- A trace between two names in a column crosses their side of the flag. -/
theorem crossesSide_columnTrace {C : Column τ} {a b : Fin 3} {k h : ℕ}
    (hk : k < edgeCount x C.edge)
    (hc : ¬ (h < stackHeight (N.columnNames C a) k ↔ h < stackHeight (N.columnNames C b) k)) :
    CrossesSide (N.columnTrace C k hk h).1 (N.names a) (N.names b)
      (N.columnTrace C k hk h).2 := by
  have ha := N.stackHeight_le C a hk
  have hb := N.stackHeight_le C b hk
  show CrossesSide (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) _ _ _
  rw [CrossesSide, (N.flagHeight_flagAt C a hk).1, (N.flagHeight_flagAt C b hk).1]
  simp only [columnRegion, columnTrace]
  split_ifs <;> omega

/-- A trace between two names in a column. -/
theorem isTrace_columnTrace {C : Column τ} {a b : Fin 3} {k h : ℕ}
    (hk : k < edgeCount x C.edge)
    (hc : ¬ (h < stackHeight (N.columnNames C a) k ↔ h < stackHeight (N.columnNames C b) k)) :
    N.IsTrace (N.columnTrace C k hk h).1 (N.columnTrace C k hk h).2 :=
  isTrace_of_crossesSide (N.crossesSide_columnTrace hk hc)

/-- A curve crosses below the last gap. -/
theorem lt_edgeCount_of_crosses {C : Column τ} {a b : Fin 3} {i c : ℕ}
    (hi : i ≤ edgeCount x C.edge) (hc : Crosses (N.columnNames C a) (N.columnNames C b) i c) :
    i < edgeCount x C.edge ∧ c < N.columnTotal C := by
  have ha := Nat.count_monotone (fun j => N.columnNames C a j = true) hi
  have hb := Nat.count_monotone (fun j => N.columnNames C b j = true) hi
  simp only [N.count_columnNames] at ha hb
  unfold Crosses at hc
  refine ⟨lt_of_le_of_ne hi fun h => ?_, by omega⟩
  subst h
  simp only [N.count_columnNames] at hc
  exact hc trivial

/-- **The two traces at a gap of a column are twins.** -/
theorem twin_columnTrace {C : Column τ} {a b : Fin 3} {k c : ℕ} (hk : k < edgeCount x C.edge)
    (hk₁ : k + 1 < edgeCount x C.edge)
    (hc : Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c) :
    N.twin (N.columnTrace C k hk (2 * c)) = N.columnTrace C (k + 1) hk₁ (2 * c + 1) := by
  have key : ∀ (C : Column τ) (k c : ℕ) (hk : k < edgeCount x C.edge)
      (hk₁ : k + 1 < edgeCount x C.edge), k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 →
      N.IsTrace (N.columnTrace C k hk (2 * c)).1 (N.columnTrace C k hk (2 * c)).2 →
      N.twin (N.columnTrace C k hk (2 * c)) = N.columnTrace C (k + 1) hk₁ (2 * c + 1) := by
    intro C k c hk hk₁ hα htr
    let φ : CellFlag x :=
      ⟨C.edge.1.1, C.face, C.edge.1.2.1, C.edge.1.2.2, k, C.face_ne_fst, C.face_ne_snd,
        C.edge.2, hα⟩
    have e : N.columnTrace C k hk (2 * c) = (φ, 2 * c) :=
      Prod.ext (flagAt_of_lt C.edge C.face _ _ k hk hα) (if_pos hα)
    rw [e] at htr ⊢
    rw [N.twin_even htr]
    refine Prod.ext rfl ?_
    show (if k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then 2 * c + 1
      else 2 * (N.columnTotal C - c - 1)) = _
    simp only [columnTrace]
    split_ifs <;> omega
  have htr := N.isTrace_columnTrace hk (crosses_iff_two_mul_lt.1 hc)
  by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · exact key C k c hk hk₁ hα htr
  obtain ⟨-, hcT⟩ := N.lt_edgeCount_of_crosses hk₁.le hc
  have hn : edgeCount x C.reverse.edge = edgeCount x C.edge := edgeCount_reverse x C.edge
  have hsum := edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd
  have e₁ : oppositeIndex (edgeCount x C.edge) (k + 1) + 1 =
      oppositeIndex (edgeCount x C.edge) k := by
    unfold oppositeIndex
    omega
  have hj : oppositeIndex (edgeCount x C.edge) (k + 1) < edgeCount x C.reverse.edge :=
    hn.symm ▸ (oppositeIndex_lt hk₁).1
  have hj₁ : oppositeIndex (edgeCount x C.edge) (k + 1) + 1 < edgeCount x C.reverse.edge :=
    e₁ ▸ hn.symm ▸ (oppositeIndex_lt hk).1
  have r₁ := N.columnTrace_reverse (C := C) (h := 2 * c + 1) hk₁ hj (by omega)
  have r₀ := N.columnTrace_reverse (C := C) (h := 2 * c) hk (hn.symm ▸ (oppositeIndex_lt hk).1)
    (by omega)
  rw [show 2 * N.columnTotal C - (2 * c + 1 + 1) = 2 * (N.columnTotal C - 1 - c) by omega] at r₁
  rw [show 2 * N.columnTotal C - (2 * c + 1) = 2 * (N.columnTotal C - 1 - c) + 1 by omega] at r₀
  simp only [← e₁] at r₀
  have htr₁ : N.IsTrace (N.columnTrace C (k + 1) hk₁ (2 * c + 1)).1
      (N.columnTrace C (k + 1) hk₁ (2 * c + 1)).2 :=
    N.isTrace_columnTrace hk₁ (crosses_iff_two_mul_succ_lt.1 hc)
  rw [← r₁] at htr₁ ⊢
  rw [← r₀]
  have h := key C.reverse _ _ hj hj₁ (show _ < arcSum x (C.edge.1.1, C.face) C.edge.1.2.2 by
    unfold oppositeIndex; omega) htr₁
  rw [← h, N.twin_twin htr₁]

/-- Two related columns have the twins of their related traces related. -/
theorem twin_step {C C' : Column τ} {a b : Fin 3} {m : ℕ} (hm : m ≤ edgeCount x C.edge)
    (hm' : m ≤ edgeCount x C'.edge)
    (heq : Nat.count (fun i => N.columnNames C a i = true) m =
      Nat.count (fun i => N.columnNames C b i = true) m)
    (hcount : ∀ i ≤ m, Nat.count (fun j => N.columnNames C' a j = true) i =
        Nat.count (fun j => N.columnNames C a j = true) i ∧
      Nat.count (fun j => N.columnNames C' b j = true) i =
        Nat.count (fun j => N.columnNames C b j = true) i)
    (hstep : ∀ k h (hk : k < edgeCount x C.edge) (hk' : k < edgeCount x C'.edge), k < m →
      ¬ (h < stackHeight (N.columnNames C a) k ↔ h < stackHeight (N.columnNames C b) k) →
      N.TraceStep (N.columnTrace C k hk h) (N.columnTrace C' k hk' h))
    {k h : ℕ} (hk : k < edgeCount x C.edge) (hk' : k < edgeCount x C'.edge) (hkm : k < m)
    (hc : ¬ (h < stackHeight (N.columnNames C a) k ↔ h < stackHeight (N.columnNames C b) k)) :
    N.TraceStep (N.twin (N.columnTrace C k hk h)) (N.twin (N.columnTrace C' k hk' h)) := by
  have hcross : ∀ i ≤ m, ∀ c, Crosses (N.columnNames C a) (N.columnNames C b) i c →
      i < m ∧ Crosses (N.columnNames C' a) (N.columnNames C' b) i c := fun i hi c hc => by
    refine ⟨lt_of_le_of_ne hi fun h => ?_, ?_⟩
    · subst h
      exact not_crosses_of_count_eq heq c hc
    · rwa [Crosses, (hcount i hi).1, (hcount i hi).2]
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · have hc₁ := crosses_iff_two_mul_lt.2 hc
    obtain ⟨hlt, hc'⟩ := hcross (k + 1) hkm c hc₁
    rw [N.twin_columnTrace hk (by omega) hc₁, N.twin_columnTrace hk' (by omega) hc']
    exact hstep _ _ _ _ hlt (crosses_iff_two_mul_succ_lt.1 hc₁)
  · have hc₁ := crosses_iff_two_mul_succ_lt.2 hc
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      subst h0
      exact not_crosses_of_count_eq (by simp) c hc₁
    obtain ⟨-, hc'⟩ := hcross (j + 1) hkm.le c hc₁
    have hj : j < edgeCount x C.edge := by omega
    have hj' : j < edgeCount x C'.edge := by omega
    rw [← N.twin_columnTrace hj hk hc₁, ← N.twin_columnTrace hj' hk' hc',
      N.twin_twin (N.isTrace_columnTrace hj (crosses_iff_two_mul_lt.1 hc₁)),
      N.twin_twin (N.isTrace_columnTrace hj' (crosses_iff_two_mul_lt.1 hc'))]
    exact hstep _ _ _ _ (by omega) (crosses_iff_two_mul_lt.1 hc₁)

/-- A trace between two names is below twice the total. -/
theorem lt_two_mul_columnTotal {C : Column τ} {a b : Fin 3} {k h : ℕ}
    (hk : k < edgeCount x C.edge)
    (hc : ¬ (h < stackHeight (N.columnNames C a) k ↔ h < stackHeight (N.columnNames C b) k)) :
    h < 2 * N.columnTotal C := by
  have ha := N.stackHeight_le C a hk
  have hb := N.stackHeight_le C b hk
  omega

/-- Twins in the other face at the edge. -/
theorem twin_step_side {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hc : ¬ (h < stackHeight (N.columnNames C 0) k ↔ h < stackHeight (N.columnNames C 2) k)) :
    N.TraceStep (N.twin (N.columnTrace C k hk h)) (N.twin (N.columnTrace C.side k hk h)) :=
  N.twin_step (C := C) (C' := C.side) (a := 0) (b := 2) le_rfl le_rfl
    ((N.count_columnNames C 0).trans (N.count_columnNames C 2).symm)
    (fun i _ => by simp only [(N.columnNames_side C).1, (N.columnNames_side C).2, and_self])
    (fun k h hk hk' hkm hc => Or.inr (Or.inl
      ⟨N.crossesSide_columnTrace (a := 0) (b := 2) hk hc,
        N.columnTrace_side hk (N.lt_two_mul_columnTotal hk hc)⟩))
    hk hk hk hc

/-- Twins in the tetrahedron on the other side. -/
theorem twin_step_sheet {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hk' : k < edgeCount x (C.sheet g).edge)
    (hc : ¬ (h < stackHeight (N.columnNames C 1) k ↔ h < stackHeight (N.columnNames C 2) k)) :
    N.TraceStep (N.twin (N.columnTrace C k hk h))
      (N.twin (N.columnTrace (C.sheet g) k hk' h)) :=
  N.twin_step (C := C) (C' := C.sheet g) (a := 1) (b := 2) le_rfl (edgeCount_sheet hx C).ge
    ((N.count_columnNames C 1).trans (N.count_columnNames C 2).symm)
    (fun i _ => by simp only [(N.columnNames_sheet C).1, (N.columnNames_sheet C).2, and_self])
    (fun k h hk hk' hkm hc => Or.inr (Or.inr
      ⟨N.crossesSide_columnTrace (a := 1) (b := 2) hk hc, N.columnTrace_sheet hk hk'⟩))
    hk hk' hk hc

/-- Twins at the other end of an arc. -/
theorem twin_step_otherEnd {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1)
    (hc : ¬ (h < stackHeight (N.columnNames C 0) k ↔ h < stackHeight (N.columnNames C 1) k)) :
    N.TraceStep (N.twin (N.columnTrace C k hk h))
      (N.twin (N.columnTrace C.otherEnd k (lt_edgeCount_otherEnd hα) h)) := by
  have hle : arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 ≤ edgeCount x C.edge := by
    rw [edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd]
    exact Nat.le_add_right _ _
  have hle' : arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 ≤ edgeCount x C.otherEnd.edge := by
    rw [edgeCount_eq x C.otherEnd.edge C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd]
    exact Nat.le_add_right _ _
  have hcor : ∀ m : CellFlag x → Bool,
      Nat.count (fun i => edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd i = true)
          (arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) =
        Nat.count (fun i => cornerStack m C.edge.1.1 C.face_ne_fst C.face_ne_snd C.edge.2 i = true)
          (arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) := fun m =>
    count_congr fun i hi => edgeStack_eq_cornerStack m _ _ C.face_ne_fst C.face_ne_snd hi
  exact N.twin_step (C := C) (C' := C.otherEnd) (a := 0) (b := 1) hle hle'
    ((hcor N.piece).trans ((N.balance_corner _ _ _ _ _ _ _).trans (hcor N.arc).symm))
    (fun i hi => ⟨count_congr fun j hj => (N.columnNames_otherEnd C (lt_of_lt_of_le hj hi)).1,
      count_congr fun j hj => (N.columnNames_otherEnd C (lt_of_lt_of_le hj hi)).2⟩)
    (fun k h hk hk' hkm hc => Or.inl ⟨N.crossesSide_columnTrace (a := 0) (b := 1) hk hc,
      N.columnTrace_otherEnd hkm hk⟩)
    hk (lt_edgeCount_otherEnd hα) hα hc

variable {N} in
/-- **Steps commute with twins.** -/
theorem TraceStep.twin {p q : CellFlag x × ℕ} (h : N.TraceStep p q) :
    N.TraceStep (N.twin p) (N.twin q) := by
  obtain ⟨φ, v⟩ := p
  have hk : φ.index < edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
  have hp : N.columnTrace (flagColumn φ) φ.index hk v = (φ, v) := N.columnTrace_flagColumn φ v
  have hh : ∀ s, flagHeight (N.names s) φ =
      stackHeight (N.columnNames (flagColumn φ) s) φ.index := fun s => rfl
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · change ¬ (v < flagHeight (N.names 0) φ ↔ v < flagHeight (N.names 1) φ) at hc
    rw [hh, hh] at hc
    have key := N.twin_step_otherEnd hk φ.index_lt hc
    rw [N.columnTrace_otherEnd φ.index_lt hk, hp] at key
    exact key
  · change ¬ (v < flagHeight (N.names 0) φ ↔ v < flagHeight (N.names 2) φ) at hc
    rw [hh, hh] at hc
    have key := N.twin_step_side hk hc
    rw [N.columnTrace_side hk (N.lt_two_mul_columnTotal hk hc), hp] at key
    exact key
  · change ¬ (v < flagHeight (N.names 1) φ ↔ v < flagHeight (N.names 2) φ) at hc
    rw [hh, hh] at hc
    have key := N.twin_step_sheet hk ((edgeCount_sheet hx (flagColumn φ)).symm ▸ hk) hc
    rw [N.columnTrace_sheet hk, hp] at key
    exact key

/-- A trace curve consists of traces. -/
theorem isTrace_iff_of_traceSetoid {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    N.IsTrace p.1 p.2 ↔ N.IsTrace q.1 q.2 := by
  induction h with
  | rel p q h => exact iff_of_true h.isTrace.1 h.isTrace.2
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- **The twins of a trace curve form a trace curve.** -/
theorem twin_traceSetoid {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    N.traceSetoid (N.twin p) (N.twin q) := by
  induction h with
  | rel p q h => exact Relation.EqvGen.rel _ _ h.twin
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **A curve has at most two trace curves.** -/
theorem traceSetoid_or_of_curve {p q : CellFlag x × ℕ} (h : N.curveSetoid p q) :
    (N.IsTrace p.1 p.2 ↔ N.IsTrace q.1 q.2) ∧
      (N.IsTrace p.1 p.2 → N.traceSetoid p q ∨ N.traceSetoid (N.twin p) q) := by
  induction h with
  | rel p q h =>
    rcases h with h | ⟨ht, rfl⟩
    · exact ⟨iff_of_true h.isTrace.1 h.isTrace.2, fun _ => Or.inl (Relation.EqvGen.rel _ _ h)⟩
    · exact ⟨iff_of_true ht (N.isTrace_twin ht), fun _ => Or.inr (Setoid.refl' _ _)⟩
  | refl p => exact ⟨Iff.rfl, fun _ => Or.inl (Setoid.refl' _ _)⟩
  | symm p q _ ih =>
    refine ⟨ih.1.symm, fun hq => ?_⟩
    rcases ih.2 (ih.1.2 hq) with h | h
    · exact Or.inl (Setoid.symm' _ h)
    · have h' := N.twin_traceSetoid h
      rw [N.twin_twin (ih.1.2 hq)] at h'
      exact Or.inr (Setoid.symm' _ h')
  | trans p q r _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hp => ?_⟩
    rcases ih.2 hp with h | h <;> rcases ih'.2 (ih.1.1 hp) with h' | h'
    · exact Or.inl (Setoid.trans' _ h h')
    · exact Or.inr (Setoid.trans' _ (N.twin_traceSetoid h) h')
    · exact Or.inr (Setoid.trans' _ h h')
    · have h'' := N.twin_traceSetoid h
      rw [N.twin_twin hp] at h''
      exact Or.inl (Setoid.trans' _ h'' h')

/-- The regions beside a trace. -/
theorem isRegion_traceSide {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.IsRegion (traceSide p j).1 (traceSide p j).2 := by
  unfold traceSide
  dsimp only
  split_ifs
  exacts [hp.isRegion.1, hp.isRegion.2]

/-- A side of a trace, read from the other face. -/
theorem traceSide_sideFlip (φ : CellFlag x) {T h : ℕ} (hh : h < 2 * T) (j : Bool) :
    traceSide (φ.sideFlip, traceHeight φ T h) j =
      (φ.sideFlip, sideHeight φ T (traceSide (φ, h) j).2) := by
  unfold traceSide traceHeight sideHeight
  refine Prod.ext rfl ?_
  dsimp only
  generalize φ.sideFlip.corner = a
  generalize φ.corner = b
  by_cases hcor : a = b
  · simp [hcor]
  · simp only [if_neg hcor]
    have hm := Nat.mod_two_eq_zero_or_one h
    have hrev : (2 * T - (h + 1)) % 2 = 1 - h % 2 := by omega
    cases j <;> rcases hm with hm | hm <;> rw [hm] at hrev <;> simp [hm, hrev] <;> omega

/-- **The patches beside a trace curve.** -/
theorem patchSetoid_traceSide {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) (j : Bool) :
    N.patchSetoid (traceSide p j) (traceSide q j) := by
  induction h with
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'
  | rel p q h =>
    refine Relation.EqvGen.rel _ _ ?_
    have hsur : ∀ {a b : CellFlag x → Bool}, CrossesSide p.1 a b p.2 →
        Surrounds (traceSide p j).1 a b (traceSide p j).2 := fun {a b} hc => by
      simp only [CrossesSide] at hc
      have hb : (traceSide p j).2 = p.2 ∨ (traceSide p j).2 = p.2 + 1 := by
        by_cases h : decide (p.2 % 2 = 1) = j
        · exact Or.inl (if_pos h)
        · exact Or.inr (if_neg h)
      show min _ _ ≤ _ ∧ _
      rw [show (traceSide p j).1 = p.1 from rfl]
      generalize flagHeight a p.1 = u at hc ⊢
      generalize flagHeight b p.1 = w at hc ⊢
      generalize (traceSide p j).2 = r at hb ⊢
      omega
    obtain ⟨φ, v⟩ := p
    rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
    · exact Or.inl ⟨hsur hc, rfl⟩
    · have h₀ : flagHeight N.piece φ ≤ 2 * N.total φ := N.flagHeight_le 0 φ
      have h₂ : flagHeight N.point φ ≤ 2 * N.total φ := N.flagHeight_le 2 φ
      have hv : v < 2 * N.total φ := by
        simp only [CrossesSide] at hc
        omega
      refine Or.inr (Or.inl ⟨hsur hc, ?_⟩)
      dsimp only
      rw [traceSide_sideFlip φ hv j, show (traceSide (φ, v) j).1 = φ from rfl]
    · exact Or.inr (Or.inr ⟨hsur hc, rfl⟩)

/-- The middle cell below and above a gap. -/
theorem middleNode_columnTrace {C : Column τ} {a b : Fin 3} {k c : ℕ}
    (hk : k < edgeCount x C.edge) (hk₁ : k + 1 ≤ edgeCount x C.edge)
    (hc : Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c) (j : Bool) :
    N.cellSetoid (middleNode (N.columnTrace C k hk (2 * c)) j)
        (C, k + 1, if j then c + 1 else c) ∧
      ∀ hk' : k + 1 < edgeCount x C.edge,
        N.cellSetoid (middleNode (N.columnTrace C (k + 1) hk' (2 * c + 1)) j)
          (C, k + 1, if j then c else c + 1) := by
  obtain ⟨-, hcT⟩ := N.lt_edgeCount_of_crosses hk₁ hc
  have hrev : ∀ v, (v = c ∨ v = c + 1) → N.cellSetoid
      (C.reverse, edgeCount x C.edge - (k + 1), N.columnTotal C - v) (C, k + 1, v) := fun v hv => by
    refine Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl ⟨⟨a, b, hk₁, ?_, ?_⟩, rfl⟩))
    all_goals
      unfold Crosses at hc
      dsimp only
      omega
  have same : ∀ (k' h : ℕ) (hk' : k' < edgeCount x C.edge),
      k' < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 →
      middleNode (N.columnTrace C k' hk' h) j = (C, middleNumber k' h j) := fun k' h hk' hα => by
    rw [middleNode_mk, columnTrace, if_pos hα, flagAt_of_lt C.edge C.face _ _ k' hk' hα]
    rfl
  have other : ∀ (k' h : ℕ) (hk' : k' < edgeCount x C.edge),
      ¬ k' < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 →
      middleNode (N.columnTrace C k' hk' h) j = (C.reverse,
        middleNumber (oppositeIndex (edgeCount x C.edge) k')
          (2 * N.columnTotal C - (h + 1)) j) := fun k' h hk' hα => by
    obtain ⟨h', e⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k' hk' hα
    rw [middleNode_mk, columnTrace, if_neg hα, e]
    rfl
  refine ⟨?_, fun hk' => ?_⟩
  · by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
    · refine Eq.subst (motive := fun z => N.cellSetoid z _) ?_ (Setoid.refl' _ _)
      rw [same k _ hk hα]
      cases j <;> simp [middleNumber]
    · rw [other k _ hk hα]
      refine Eq.subst (motive := fun z => N.cellSetoid z _) ?_
        (hrev (if j then c + 1 else c) (by cases j <;> simp))
      have hmod : (2 * N.columnTotal C - (2 * c + 1)) % 2 = 1 := by omega
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        cases j <;> simp [middleNumber, hmod, oppositeIndex] <;> omega
  · by_cases hα : k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
    · refine Eq.subst (motive := fun z => N.cellSetoid z _) ?_ (Setoid.refl' _ _)
      rw [same (k + 1) _ hk' hα]
      cases j <;> simp [middleNumber] <;> omega
    · rw [other (k + 1) _ hk' hα]
      refine Eq.subst (motive := fun z => N.cellSetoid z _) ?_
        (hrev (if j then c else c + 1) (by cases j <;> simp))
      have hmod : (2 * N.columnTotal C - (2 * c + 1 + 1)) % 2 = 0 := by omega
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        cases j <;> simp [middleNumber, hmod, oppositeIndex] <;> omega

/-- **The middle cells of a trace are those of its twin, exchanged straight ahead.** -/
theorem middleNode_twin {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.cellSetoid (middleNode (N.twin p) (!j)) (middleNode p j) := by
  have key : ∀ φ c, N.IsTrace φ (2 * c) → ∀ j,
      N.cellSetoid (middleNode (N.twin (φ, 2 * c)) (!j)) (middleNode (φ, 2 * c) j) := by
    intro φ c ht j
    obtain ⟨s, t, hst⟩ := (N.isTrace_iff φ _).1 ht
    have hh : ∀ s, flagHeight (N.names s) φ =
        stackHeight (N.columnNames (flagColumn φ) s) φ.index := fun s => rfl
    rw [hh, hh] at hst
    have hc := crosses_iff_two_mul_lt.2 hst
    have hk : φ.index < edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
    have hk₁ : φ.index + 1 < edgeCount x (flagColumn φ).edge := N.index_add_one_lt ht
    have hp : N.columnTrace (flagColumn φ) φ.index hk (2 * c) = (φ, 2 * c) :=
      N.columnTrace_flagColumn φ _
    have h₁ := (N.middleNode_columnTrace hk hk₁.le hc j).1
    have h₃ := (N.middleNode_columnTrace hk hk₁.le hc (!j)).2 hk₁
    rw [← N.twin_columnTrace hk hk₁ hc, hp] at h₃
    rw [hp] at h₁
    refine Setoid.trans' _ h₃ (Setoid.symm' _ ?_)
    cases j <;> simpa using h₁
  obtain ⟨φ, v⟩ := p
  obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
  · exact key φ c hp j
  · have hq := N.isTrace_twin (p := (φ, 2 * c + 1)) hp
    have h2 := N.twin_twin (p := (φ, 2 * c + 1)) hp
    rw [N.twin_odd] at hq h2 ⊢
    have h := key _ c hq (!j)
    rw [h2, Bool.not_not] at h
    exact Setoid.symm' _ h

variable {N} in
/-- The traces of one curve are in one component. -/
theorem flagSetoid_of_traceSetoid {a b : CellFlag x × ℕ} (h : N.traceSetoid a b) :
    FlagSurface.flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) a.1 b.1 := by
  induction h with
  | rel a b h =>
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [FlagSurface.flagSetoid_apply₀ _ _ _ a.1, FlagSurface.flagSetoid_apply₁ _ _ _ a.1,
      FlagSurface.flagSetoid_apply₂ _ _ _ a.1]
  | refl a => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable {N} in
/-- The regions of one patch are in one component. -/
theorem flagSetoid_of_patchSetoid {a b : CellFlag x × ℕ} (h : N.patchSetoid a b) :
    FlagSurface.flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) a.1 b.1 := by
  induction h with
  | rel a b h =>
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [FlagSurface.flagSetoid_apply₀ _ _ _ a.1, FlagSurface.flagSetoid_apply₁ _ _ _ a.1,
      FlagSurface.flagSetoid_apply₂ _ _ _ a.1]
  | refl a => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

end Naming

end NormalSurfaces.Haken

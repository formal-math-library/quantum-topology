/-
The cells between the sheets of a named surface.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Column
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Patches

/-!
# Cells between sheets

An edge of a tetrahedron with one of the faces at it is a column.  In a column a gap between
sheets is cut by the crossing curves into cells, numbered by the thresholds.  Two numbers name one
cell of the space when they are one number read from the other end of the edge, in the other face
at the edge, in the tetrahedron glued there, or at the other end of the arcs of a corner.

## Main definitions

* `NormalSurfaces.Haken.Column`: the columns, with `reverse`, `side`, `sheet`, `otherEnd`.
* `NormalSurfaces.Haken.Naming.columnRegion`: a region of a sheet of a column.
* `NormalSurfaces.Haken.Naming.cellSetoid`: the cells.

## Main results

* `NormalSurfaces.Haken.Naming.columnRegion_reverse`, `columnRegion_side`, `columnRegion_sheet`,
  `columnRegion_otherEnd`: one region seen in related columns lies in one patch.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- An edge of a tetrahedron with a face at it. -/
@[ext]
structure Column (τ : Type) where
  /-- The edge, read from its first end. -/
  edge : OrientedEdge τ
  /-- The face. -/
  face : Fin 4
  /-- The first end lies in the face. -/
  face_ne_fst : face ≠ edge.1.2.1
  /-- The second end lies in the face. -/
  face_ne_snd : face ≠ edge.1.2.2

namespace Column

variable (C : Column τ)

/-- The column read from the other end. -/
def reverse : Column τ := ⟨C.edge.reverse, C.face, C.face_ne_snd, C.face_ne_fst⟩

/-- The column in the other face at the edge. -/
def side : Column τ :=
  ⟨C.edge, fourthCorner C.face C.edge.1.2.1 C.edge.1.2.2,
    (fourthCorner_ne _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).2.1,
    (fourthCorner_ne _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).2.2⟩

/-- The column at the other edge of the face through the first end. -/
def otherEnd : Column τ where
  edge := ⟨(C.edge.1.1, C.edge.1.2.1, fourthCorner C.face C.edge.1.2.1 C.edge.1.2.2),
    (fourthCorner_ne _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).2.1.symm⟩
  face := C.face
  face_ne_fst := C.face_ne_fst
  face_ne_snd := (fourthCorner_ne _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).1.symm

/-- The column in the tetrahedron glued to the face. -/
def sheet (g : TetrahedralGluing τ) : Column τ where
  edge := ⟨((g.partner (C.edge.1.1, C.face)).1, g.vertexMap (C.edge.1.1, C.face) C.edge.1.2.1,
    g.vertexMap (C.edge.1.1, C.face) C.edge.1.2.2), (g.vertexMap _).injective.ne C.edge.2⟩
  face := (g.partner (C.edge.1.1, C.face)).2
  face_ne_fst := g.vertexMap_self (C.edge.1.1, C.face) ▸
    (g.vertexMap _).injective.ne C.face_ne_fst
  face_ne_snd := g.vertexMap_self (C.edge.1.1, C.face) ▸
    (g.vertexMap _).injective.ne C.face_ne_snd

end Column

/-- The column of a flag. -/
def flagColumn (φ : CellFlag x) : Column τ :=
  ⟨φ.edge, φ.face, φ.face_ne_corner, φ.face_ne_far⟩

/-- The node beside a region of a flag: with `true` on the side away from the corner. -/
def sideNode (p : CellFlag x × ℕ) (up : Bool) : Column τ × ℕ × ℕ :=
  (flagColumn p.1, if up then (p.1.index + 1, (p.2 + 1) / 2) else (p.1.index, p.2 / 2))

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The names of a column. -/
def columnNames (C : Column τ) (s : Fin 3) : ℕ → Bool :=
  edgeStack (N.names s) C.edge C.face C.face_ne_fst C.face_ne_snd

/-- The total of a column. -/
def columnTotal (C : Column τ) : ℕ :=
  Nat.count (fun i => N.columnNames C 2 i = true) (edgeCount x C.edge)

/-- The three names of a column have its total. -/
theorem count_columnNames (C : Column τ) (s : Fin 3) :
    Nat.count (fun i => N.columnNames C s i = true) (edgeCount x C.edge) = N.columnTotal C := by
  fin_cases s
  · exact (N.count_edgeStack_piece _ _ _ _).trans (N.balance_edge _ _ _ _)
  · exact N.balance_edge _ _ _ _
  · rfl

/-- The region `h` of the sheet `k` of a column, on its flag. -/
def columnRegion (C : Column τ) (k : ℕ) (hk : k < edgeCount x C.edge) (h : ℕ) :
    CellFlag x × ℕ :=
  (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk,
    if k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then h else 2 * N.columnTotal C - h)

/-- A region of a flag is a region of its column. -/
theorem columnRegion_flagColumn (φ : CellFlag x) (h : ℕ) :
    N.columnRegion (flagColumn φ) φ.index φ.index_lt_edgeCount h = (φ, h) :=
  Prod.ext φ.flagAt_edge (if_pos φ.index_lt)

/-- A column has one total from both ends. -/
theorem columnTotal_reverse (C : Column τ) : N.columnTotal C.reverse = N.columnTotal C := by
  unfold columnTotal
  rw [show edgeCount x C.reverse.edge = edgeCount x C.edge from edgeCount_reverse x C.edge,
    count_congr (u := N.columnNames C.reverse 2)
      (v := reverseStack (N.columnNames C 2) (edgeCount x C.edge))
      fun i hi => edgeStack_reverse _ C.edge C.face C.face_ne_fst C.face_ne_snd hi]
  have h := count_reverseStack (u := N.columnNames C 2) (le_refl (edgeCount x C.edge))
  rwa [Nat.sub_self, Nat.count_zero, add_zero] at h

/-- **One region, read from the other end.** -/
theorem columnRegion_reverse (C : Column τ) {k : ℕ} (hk : k < edgeCount x C.edge)
    (hk' : oppositeIndex (edgeCount x C.edge) k < edgeCount x C.reverse.edge) {h : ℕ}
    (hh : h ≤ 2 * N.columnTotal C) :
    N.columnRegion C.reverse (oppositeIndex (edgeCount x C.edge) k) hk'
      (2 * N.columnTotal C - h) = N.columnRegion C k hk h := by
  refine Prod.ext (flagAt_reverse C.edge C.face C.face_ne_fst C.face_ne_snd k hk) ?_
  have hn := edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd
  simp only [columnRegion, columnTotal_reverse]
  show (if oppositeIndex (edgeCount x C.edge) k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.2
    then _ else _) = _
  unfold oppositeIndex
  split_ifs <;> omega

/-- A height in a column is at most twice its total. -/
theorem stackHeight_le (C : Column τ) (s : Fin 3) {k : ℕ} (hk : k < edgeCount x C.edge) :
    stackHeight (N.columnNames C s) k ≤ 2 * N.columnTotal C := by
  have hmono := Nat.count_monotone fun i => N.columnNames C s i = true
  have h₁ := hmono hk.le
  have h₂ := hmono (show k + 1 ≤ edgeCount x C.edge by omega)
  simp only [N.count_columnNames] at h₁ h₂
  unfold stackHeight
  omega

/-- At a sheet counted from the first end a height is that of the flag, else it is reversed. -/
theorem flagHeight_flagAt (C : Column τ) (s : Fin 3) {k : ℕ} (hk : k < edgeCount x C.edge) :
    flagHeight (N.names s) (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) =
      (N.columnRegion C k hk (stackHeight (N.columnNames C s) k)).2 ∧
    N.total (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) = N.columnTotal C := by
  unfold columnRegion
  by_cases hc : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · rw [if_pos hc, flagAt_of_lt C.edge C.face _ _ k hk hc]
    exact ⟨rfl, rfl⟩
  · rw [if_neg hc]
    obtain ⟨h', e⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk hc
    rw [e]
    refine ⟨?_, N.columnTotal_reverse C⟩
    show stackHeight (N.columnNames C.reverse s) (oppositeIndex (edgeCount x C.edge) k) = _
    have hop := oppositeIndex_lt hk
    rw [stackHeight_congr (u := N.columnNames C.reverse s)
      (v := reverseStack (N.columnNames C s) (edgeCount x C.edge)) fun i hi =>
        edgeStack_reverse _ C.edge C.face C.face_ne_fst C.face_ne_snd (lt_of_le_of_lt hi hop.1)]
    have hrev := stackHeight_reverseStack (u := N.columnNames C s) hop.1
    rw [N.count_columnNames, show edgeCount x C.edge - 1 - oppositeIndex (edgeCount x C.edge) k =
      k by unfold oppositeIndex; omega] at hrev
    omega

/-- The number `h` lies between the heights of two names on the sheet `k` of a column. -/
def ColumnSurrounds (C : Column τ) (a b : Fin 3) (k h : ℕ) : Prop :=
  min (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k) ≤ h ∧
    h ≤ max (stackHeight (N.columnNames C a) k) (stackHeight (N.columnNames C b) k)

variable {N}

/-- A region surrounded in a column is surrounded on its flag. -/
theorem ColumnSurrounds.surrounds {C : Column τ} {a b : Fin 3} {k h : ℕ}
    (hs : N.ColumnSurrounds C a b k h) (hk : k < edgeCount x C.edge) :
    Surrounds (N.columnRegion C k hk h).1 (N.names a) (N.names b) (N.columnRegion C k hk h).2 := by
  obtain ⟨h₁, h₂⟩ := hs
  have ha := N.stackHeight_le C a hk
  have hb := N.stackHeight_le C b hk
  show Surrounds (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) _ _ _
  rw [Surrounds, (N.flagHeight_flagAt C a hk).1, (N.flagHeight_flagAt C b hk).1]
  simp only [columnRegion]
  split_ifs <;> omega

variable (N)

/-- The pieces and the points are named alike in the two faces at the edge. -/
theorem columnNames_side (C : Column τ) :
    N.columnNames C.side 0 = N.columnNames C 0 ∧ N.columnNames C.side 2 = N.columnNames C 2 := by
  have key : ∀ m : CellFlag x → Bool, (∀ φ, m φ.sideFlip = m φ) →
      edgeStack m C.side.edge C.side.face C.side.face_ne_fst C.side.face_ne_snd =
        edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd := fun m hm => funext fun i => by
    unfold edgeStack
    by_cases h : i < edgeCount x C.edge
    · rw [dif_pos h, dif_pos (show i < edgeCount x C.side.edge from h)]
      exact (congrArg m (sideFlip_flagAt C.edge C.face C.face_ne_fst C.face_ne_snd i h).symm).trans
        (hm _)
    · rw [dif_neg h, dif_neg (show ¬ i < edgeCount x C.side.edge from h)]
  exact ⟨key _ N.piece_sideFlip, key _ N.point_sideFlip⟩

/-- The two columns at an edge of a tetrahedron have one total. -/
theorem columnTotal_side (C : Column τ) : N.columnTotal C.side = N.columnTotal C := by
  unfold columnTotal
  rw [(N.columnNames_side C).2]
  rfl

/-- The corner of the flag of a sheet of a column. -/
theorem corner_flagAt (C : Column τ) {k : ℕ} (hk : k < edgeCount x C.edge) :
    (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk).corner =
      if k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then C.edge.1.2.1 else C.edge.1.2.2 := by
  split_ifs with hD
  · rw [flagAt_of_lt C.edge C.face _ _ k hk hD]
  · obtain ⟨h', e⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk hD
    rw [e]

/-- The arithmetic of reading one number of at most `M` in two faces. -/
theorem ite_eq_sideHeight {P Q : Prop} [Decidable P] [Decidable Q] {a b : Fin 4} (hab : a ≠ b)
    {M h : ℕ} (hh : h ≤ M) :
    (if Q then h else M - h) =
      if (if Q then a else b) = (if P then a else b) then (if P then h else M - h)
      else M - (if P then h else M - h) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hab, Ne.symm hab]
  omega

/-- **One region in the other face at the edge.** -/
theorem columnRegion_side {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hs : N.ColumnSurrounds C 0 2 k h) :
    N.patchSetoid (N.columnRegion C k hk h) (N.columnRegion C.side k hk h) := by
  refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨hs.surrounds hk, ?_⟩))
  have hflip := sideFlip_flagAt (x := x) C.edge C.face C.face_ne_fst C.face_ne_snd k hk
  refine Prod.ext hflip.symm ?_
  have hh : h ≤ 2 * N.columnTotal C :=
    hs.2.trans (max_le (N.stackHeight_le C 0 hk) (N.stackHeight_le C 2 hk))
  have hc₂ : (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk).sideFlip.corner = _ :=
    (congrArg CellFlag.corner hflip).trans (corner_flagAt C.side hk)
  unfold sideHeight columnRegion
  rw [N.columnTotal_side, (N.flagHeight_flagAt C 2 hk).2, hc₂, corner_flagAt C hk]
  dsimp only
  rw [show C.side.edge = C.edge from rfl]
  generalize arcSum x (C.edge.1.1, C.side.face) C.edge.1.2.1 = α₂
  generalize arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 = α₁
  generalize N.columnTotal C = T at hh
  exact ite_eq_sideHeight C.edge.2 hh

/-- The glued edge has as many points. -/
theorem edgeCount_sheet
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (C : Column τ) :
    edgeCount x (C.sheet g).edge = edgeCount x C.edge := by
  rw [edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd,
    edgeCount_eq x (C.sheet g).edge (C.sheet g).face_ne_fst (C.sheet g).face_ne_snd,
    hx (C.edge.1.1, C.face) C.edge.1.2.1, hx (C.edge.1.1, C.face) C.edge.1.2.2]
  rfl

/-- The flags of a column in the two tetrahedra. -/
theorem sheetFlip_flagAt
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (C : Column τ)
    {k : ℕ} (hk : k < edgeCount x C.edge) (hk' : k < edgeCount x (C.sheet g).edge) :
    g.sheetFlip hx (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) =
      flagAt x (C.sheet g).edge (C.sheet g).face (C.sheet g).face_ne_fst (C.sheet g).face_ne_snd
        k hk' := by
  have hα := hx (C.edge.1.1, C.face) C.edge.1.2.1
  by_cases h : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · rw [flagAt_of_lt C.edge C.face _ _ k hk h,
      flagAt_of_lt (C.sheet g).edge (C.sheet g).face _ _ k hk' (hα ▸ h)]
    rfl
  · obtain ⟨h₁, e₁⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk h
    obtain ⟨h₂, e₂⟩ := flagAt_of_not_lt (C.sheet g).edge (C.sheet g).face
      (C.sheet g).face_ne_fst (C.sheet g).face_ne_snd k hk' (hα ▸ h)
    rw [e₁, e₂]
    simp only [edgeCount_sheet hx C]
    rfl

/-- The arcs and the points are named alike in the two tetrahedra. -/
theorem columnNames_sheet (C : Column τ) :
    N.columnNames (C.sheet g) 1 = N.columnNames C 1 ∧
      N.columnNames (C.sheet g) 2 = N.columnNames C 2 := by
  have key : ∀ m : CellFlag x → Bool, (∀ φ, m (g.sheetFlip hx φ) = m φ) →
      edgeStack m (C.sheet g).edge (C.sheet g).face (C.sheet g).face_ne_fst
          (C.sheet g).face_ne_snd =
        edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd := fun m hm => funext fun i => by
    unfold edgeStack
    by_cases h : i < edgeCount x C.edge
    · have h' : i < edgeCount x (C.sheet g).edge := (edgeCount_sheet hx C).symm ▸ h
      rw [dif_pos h, dif_pos h', ← sheetFlip_flagAt hx C h h', hm]
    · rw [dif_neg h, dif_neg (edgeCount_sheet hx C ▸ h)]
  exact ⟨key _ N.arc_sheetFlip, key _ N.point_sheetFlip⟩

/-- A column and the glued one have one total. -/
theorem columnTotal_sheet (C : Column τ) : N.columnTotal (C.sheet g) = N.columnTotal C := by
  unfold columnTotal
  rw [(N.columnNames_sheet C).2, edgeCount_sheet hx C]

/-- **One region in the tetrahedron on the other side.** -/
theorem columnRegion_sheet {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hk' : k < edgeCount x (C.sheet g).edge) (hs : N.ColumnSurrounds C 1 2 k h) :
    N.patchSetoid (N.columnRegion C k hk h) (N.columnRegion (C.sheet g) k hk' h) := by
  refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hs.surrounds hk, ?_⟩))
  refine Prod.ext (sheetFlip_flagAt hx C hk hk').symm ?_
  unfold columnRegion
  rw [N.columnTotal_sheet, hx (C.edge.1.1, C.face) C.edge.1.2.1]
  rfl

/-- A sheet at a corner is a sheet of the other column at that corner. -/
theorem lt_edgeCount_otherEnd {C : Column τ} {k : ℕ}
    (hk : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) :
    k < edgeCount x C.otherEnd.edge := by
  rw [edgeCount_eq x C.otherEnd.edge C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd]
  exact lt_of_lt_of_le hk (Nat.le_add_right _ _)

/-- The piece and the arc are named alike at the two edges of a corner. -/
theorem columnNames_otherEnd (C : Column τ) {i : ℕ}
    (hi : i < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) :
    N.columnNames C.otherEnd 0 i = N.columnNames C 0 i ∧
      N.columnNames C.otherEnd 1 i = N.columnNames C 1 i := by
  have key : ∀ m : CellFlag x → Bool, (∀ φ, m φ.endFlip = m φ) →
      edgeStack m C.otherEnd.edge C.face C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd i =
        edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd i := fun m hm => by
    refine (edgeStack_eq_cornerStack m C.otherEnd.edge C.face _ _ (i := i) hi).trans
      (Eq.trans ?_ (edgeStack_eq_cornerStack m C.edge C.face _ _ (i := i) hi).symm)
    exact (cornerStack_eq m _ _ _ hi).trans
      ((hm ⟨_, _, _, _, i, C.face_ne_fst, C.face_ne_snd, C.edge.2, hi⟩).trans
        (cornerStack_eq m C.face_ne_fst C.face_ne_snd C.edge.2 hi).symm)
  exact ⟨key _ N.piece_endFlip, key _ N.arc_endFlip⟩

/-- **One region at the other end of an arc.** -/
theorem columnRegion_otherEnd {C : Column τ} {k h : ℕ}
    (hk : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) (hk' : k < edgeCount x C.edge)
    (hs : N.ColumnSurrounds C 0 1 k h) :
    N.patchSetoid (N.columnRegion C k hk' h)
      (N.columnRegion C.otherEnd k (lt_edgeCount_otherEnd hk) h) := by
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨hs.surrounds hk', ?_⟩)
  refine Prod.ext ?_ ?_
  · show flagAt x C.otherEnd.edge C.otherEnd.face C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd k
        (lt_edgeCount_otherEnd hk) =
      (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk').endFlip
    rw [flagAt_of_lt C.otherEnd.edge C.otherEnd.face _ _ k (lt_edgeCount_otherEnd hk) hk,
      flagAt_of_lt C.edge C.face _ _ k hk' hk]
    rfl
  · exact (if_pos (show k < arcSum x (C.otherEnd.edge.1.1, C.otherEnd.face) C.otherEnd.edge.1.2.1
      from hk)).trans (if_pos hk).symm

/-- The number `v` lies between the counts of two names at the gap `i` of a column. -/
def GapSurrounds (C : Column τ) (a b : Fin 3) (i v : ℕ) : Prop :=
  i ≤ edgeCount x C.edge ∧
    min (Nat.count (fun j => N.columnNames C a j = true) i)
        (Nat.count (fun j => N.columnNames C b j = true) i) ≤ v ∧
      v ≤ max (Nat.count (fun j => N.columnNames C a j = true) i)
        (Nat.count (fun j => N.columnNames C b j = true) i)

/-- The node `q` names the cell of the node `p` in a related column. -/
def NodeStep (p q : Column τ × ℕ × ℕ) : Prop :=
  ((∃ a b, N.GapSurrounds p.1 a b p.2.1 p.2.2) ∧
      q = (p.1.reverse, edgeCount x p.1.edge - p.2.1, N.columnTotal p.1 - p.2.2)) ∨
    (N.GapSurrounds p.1 0 2 p.2.1 p.2.2 ∧ q = (p.1.side, p.2)) ∨
    (N.GapSurrounds p.1 1 2 p.2.1 p.2.2 ∧ q = (p.1.sheet g, p.2)) ∨
    (p.2.1 ≤ arcSum x (p.1.edge.1.1, p.1.face) p.1.edge.1.2.1 ∧
      N.GapSurrounds p.1 0 1 p.2.1 p.2.2 ∧ q = (p.1.otherEnd, p.2))

/-- The cells. -/
def cellSetoid : Setoid (Column τ × ℕ × ℕ) := Relation.EqvGen.setoid N.NodeStep

/-- The cells beside a surrounded region lie between the counts of the two names. -/
theorem gapSurrounds_sideNode {φ : CellFlag x} {a b : Fin 3} {h : ℕ}
    (hs : Surrounds φ (N.names a) (N.names b) h) (up : Bool) :
    N.GapSurrounds (flagColumn φ) a b (sideNode (φ, h) up).2.1 (sideNode (φ, h) up).2.2 := by
  have hlt := φ.index_lt_edgeCount
  have ha := stackHeight_halves (N.columnNames (flagColumn φ) a) φ.index
  have hb := stackHeight_halves (N.columnNames (flagColumn φ) b) φ.index
  obtain ⟨h₁, h₂⟩ := hs
  change min (stackHeight (N.columnNames (flagColumn φ) a) φ.index)
    (stackHeight (N.columnNames (flagColumn φ) b) φ.index) ≤ h at h₁
  change h ≤ max (stackHeight (N.columnNames (flagColumn φ) a) φ.index)
    (stackHeight (N.columnNames (flagColumn φ) b) φ.index) at h₂
  cases up
  · refine ⟨hlt.le, ?_, ?_⟩ <;> simp only [sideNode, if_false, Bool.false_eq_true] <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [sideNode, if_true]
    · exact hlt
    all_goals omega

/-- **The cells beside a region go with it to the other end.** -/
theorem sideNode_endStep {p q : CellFlag x × ℕ} (h : N.EndStep p q) (up : Bool) :
    N.cellSetoid (sideNode p up) (sideNode q up) := by
  obtain ⟨hs, rfl⟩ := h
  refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr ⟨?_,
    N.gapSurrounds_sideNode (a := 0) (b := 1) hs up, rfl⟩)))
  have := p.1.index_lt
  cases up
  · exact this.le
  · exact this

/-- **The cells beside a region go with it to the other tetrahedron.** -/
theorem sideNode_sheetStep {p q : CellFlag x × ℕ} (h : N.SheetStep p q) (up : Bool) :
    N.cellSetoid (sideNode p up) (sideNode q up) := by
  obtain ⟨hs, rfl⟩ := h
  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl
    ⟨N.gapSurrounds_sideNode (a := 1) (b := 2) hs up, rfl⟩)))

/-- **The cells beside a region go with it to the other face**, exchanged when the corner
changes. -/
theorem sideNode_sideStep {p q : CellFlag x × ℕ} (h : N.SideStep p q) (up : Bool) :
    N.cellSetoid (sideNode p up)
      (sideNode q (if p.1.sideFlip.corner = p.1.corner then up else !up)) := by
  obtain ⟨hs, rfl⟩ := h
  obtain ⟨φ, m⟩ := p
  have hle : m ≤ 2 * N.total φ := (isRegion_of_surrounds (a := 0) (b := 2) hs).le_total N
  have hn := φ.index_lt_edgeCount
  have h₁ : N.cellSetoid (sideNode (φ, m) up) ((flagColumn φ).side, (sideNode (φ, m) up).2) :=
    Relation.EqvGen.rel _ _
      (Or.inr (Or.inl ⟨N.gapSurrounds_sideNode (a := 0) (b := 2) hs up, rfl⟩))
  have hd := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  by_cases hc : φ.index < arcSum x (φ.tetrahedron, (flagColumn φ).side.face) φ.corner
  · have hval : φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.corner,
        φ.far, φ.index, hd.2.1, hd.2.2, φ.corner_ne_far, hc⟩ := flagAt_of_lt φ.edge _ _ _ _ hn hc
    simp only [sideHeight, hval, if_true]
    exact h₁
  · obtain ⟨h', hval'⟩ := flagAt_of_not_lt φ.edge (fourthCorner φ.face φ.corner φ.far)
      hd.2.1 hd.2.2 φ.index hn hc
    have hval : φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.far,
        φ.corner, oppositeIndex (edgeCount x φ.edge) φ.index, hd.2.2, hd.2.1,
        φ.corner_ne_far.symm, h'⟩ := hval'
    simp only [sideHeight, hval, if_neg φ.corner_ne_far.symm]
    refine Setoid.trans' _ h₁ (Relation.EqvGen.rel _ _ (Or.inl ⟨⟨0, 2, ?_⟩, ?_⟩))
    · have hg := N.gapSurrounds_sideNode (a := 0) (b := 2) hs up
      simp only [GapSurrounds, (N.columnNames_side (flagColumn φ)).1,
        (N.columnNames_side (flagColumn φ)).2] at hg ⊢
      exact hg
    · rw [N.columnTotal_side]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      all_goals
        show _ = _
        cases up <;> simp only [sideNode, oppositeIndex, Bool.not_true, Bool.not_false, if_true,
          if_false, Bool.false_eq_true]
      · show edgeCount x φ.edge - 1 - φ.index + 1 = edgeCount x φ.edge - φ.index
        omega
      · show edgeCount x φ.edge - 1 - φ.index = edgeCount x φ.edge - (φ.index + 1)
        omega
      · show (2 * N.total φ - m + 1) / 2 = N.total φ - m / 2
        omega
      · show (2 * N.total φ - m) / 2 = N.total φ - (m + 1) / 2
        omega

end Naming

end NormalSurfaces.Haken

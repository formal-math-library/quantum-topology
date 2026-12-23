/-
Names for the pieces, arcs and points of normal coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellFlags
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Words

/-!
# Namings of the cells of normal coordinates

A naming says of every piece, arc and point of coordinates `x` whether it belongs to the first of
two summands, in the same numbers seen from either of two incident cells: in every corner of a face
the arcs and their pieces, and on every edge the points and their arcs.  So at an edge of a face
three names of one stack are given, with equal totals, and their crossings are the curves along
which two surfaces with these names meet.

## Main definitions

* `NormalSurfaces.Haken.cornerStack`, `NormalSurfaces.Haken.edgeStack`: names along a stack.
* `NormalSurfaces.Haken.Naming`: the namings.
* `NormalSurfaces.Haken.flagHeight`: the height of a flag under a name.

## Main results

* `NormalSurfaces.Haken.count_edgeStack`: the two corners of an edge add up.
* `NormalSurfaces.Haken.Naming.count_edgeStack_piece`: the three totals at an edge agree.
* `NormalSurfaces.Haken.flagHeight_endFlip`, `flagHeight_sheetFlip`, `flagHeight_sideFlip`: the
  heights seen across the three sides of a flag.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The names of the arcs at the corner `b` of the face `a`, read at the edge to `e`. -/
def cornerStack (m : CellFlag x → Bool) (t : τ) {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (i : ℕ) : Bool :=
  if h : i < arcSum x (t, a) b then m ⟨t, a, b, e, i, hab, hae, hbe, h⟩ else false

/-- The names along the edge `o`, read in the face `c`. -/
def edgeStack (m : CellFlag x → Bool) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) : Bool :=
  if h : i < edgeCount x o then m (flagAt x o c hca hcb i h) else false

/-- The height of a flag under the names `m`, counted from its corner. -/
def flagHeight (m : CellFlag x → Bool) (φ : CellFlag x) : ℕ :=
  stackHeight (edgeStack m φ.edge φ.face φ.face_ne_corner φ.face_ne_far) φ.index

/-- Counts depend only on the sheets below. -/
theorem count_congr {u v : ℕ → Bool} {n : ℕ} (h : ∀ i < n, u i = v i) :
    Nat.count (fun i => u i = true) n = Nat.count (fun i => v i = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, h n (n.lt_succ_self),
      ih fun i hi => h i (hi.trans n.lt_succ_self)]

/-- A height depends only on the sheets up to its own. -/
theorem stackHeight_congr {u v : ℕ → Bool} {k : ℕ} (h : ∀ i ≤ k, u i = v i) :
    stackHeight u k = stackHeight v k := by
  rw [stackHeight, stackHeight, count_congr fun i hi => h i hi.le,
    count_congr (n := k + 1) fun i hi => h i (Nat.lt_succ_iff.1 hi)]

/-- A height and that of the reversed stack add up to twice the total. -/
theorem stackHeight_reverseStack {u : ℕ → Bool} {n k : ℕ} (hk : k < n) :
    stackHeight (reverseStack u n) k + stackHeight u (n - 1 - k) =
      2 * Nat.count (fun i => u i = true) n := by
  have h₁ := count_reverseStack (u := u) hk.le
  have h₂ := count_reverseStack (u := u) (show k + 1 ≤ n by omega)
  rw [show n - (k + 1) = n - 1 - k by omega] at h₂
  rw [show n - k = n - 1 - k + 1 by omega] at h₁
  unfold stackHeight
  omega

variable (m : CellFlag x → Bool)

/-- The name at a place of a corner is that of its flag. -/
theorem cornerStack_eq {t : τ} {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) {i : ℕ}
    (hi : i < arcSum x (t, a) b) :
    cornerStack m t hab hae hbe i = m ⟨t, a, b, e, i, hab, hae, hbe, hi⟩ :=
  dif_pos hi

/-- Near an end an edge has the names of that corner. -/
theorem edgeStack_eq_cornerStack (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) {i : ℕ} (hi : i < arcSum x (o.1.1, c) o.1.2.1) :
    edgeStack m o c hca hcb i = cornerStack m o.1.1 hca hcb o.2 i := by
  have hw : i < edgeCount x o := by rw [edgeCount_eq x o hca hcb]; omega
  rw [edgeStack, dif_pos hw, cornerStack, dif_pos hi, flagAt_of_lt o c hca hcb i hw hi]

/-- An edge read from the other end has the reversed stack. -/
theorem edgeStack_reverse (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) {i : ℕ} (hi : i < edgeCount x o) :
    edgeStack m o.reverse c hcb hca i =
      reverseStack (edgeStack m o c hca hcb) (edgeCount x o) i := by
  have hj := (oppositeIndex_lt hi).1
  have hi' : i < edgeCount x o.reverse := by rwa [edgeCount_reverse]
  show _ = edgeStack m o c hca hcb (oppositeIndex (edgeCount x o) i)
  refine (dif_pos hi').trans (Eq.trans ?_ (dif_pos hj).symm)
  refine congrArg m ?_
  have h := flagAt_reverse (x := x) o c hca hcb _ hj
  simp only [(oppositeIndex_lt hi).2] at h
  exact h

/-- The total along an edge is that of its two corners. -/
theorem count_edgeStack (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) :
    Nat.count (fun i => edgeStack m o c hca hcb i = true) (edgeCount x o) =
      Nat.count (fun i => cornerStack m o.1.1 hca hcb o.2 i = true)
          (arcSum x (o.1.1, c) o.1.2.1) +
        Nat.count (fun i => cornerStack m o.1.1 hcb hca o.2.symm i = true)
          (arcSum x (o.1.1, c) o.1.2.2) := by
  set α := arcSum x (o.1.1, c) o.1.2.1
  set β := arcSum x (o.1.1, c) o.1.2.2
  have hn : edgeCount x o = α + β := edgeCount_eq x o hca hcb
  have h₁ : Nat.count (fun i => edgeStack m o c hca hcb i = true) α =
      Nat.count (fun i => cornerStack m o.1.1 hca hcb o.2 i = true) α :=
    count_congr fun i hi => edgeStack_eq_cornerStack m o c hca hcb hi
  have h₂ : Nat.count (fun i => cornerStack m o.1.1 hcb hca o.2.symm i = true) β =
      Nat.count (fun i => reverseStack (edgeStack m o c hca hcb) (edgeCount x o) i = true) β :=
    count_congr fun i hi => by
      rw [← edgeStack_reverse m o c hca hcb (by omega)]
      exact (edgeStack_eq_cornerStack m o.reverse c hcb hca hi).symm
  have h₃ := count_reverseStack (u := edgeStack m o c hca hcb) (n := edgeCount x o) (g := β)
    (by omega)
  rw [show edgeCount x o - β = α by omega] at h₃
  omega

/-- Names that do not see the other end of an arc have one height at both ends. -/
theorem flagHeight_endFlip (hm : ∀ φ, m φ.endFlip = m φ) (φ : CellFlag x) :
    flagHeight m φ.endFlip = flagHeight m φ := by
  refine stackHeight_congr fun i hi => ?_
  have hlt : i < arcSum x (φ.tetrahedron, φ.face) φ.corner := lt_of_le_of_lt hi φ.index_lt
  refine (edgeStack_eq_cornerStack m φ.endFlip.edge φ.face _ _ (i := i) hlt).trans
    (Eq.trans ?_ (edgeStack_eq_cornerStack m φ.edge φ.face _ _ (i := i) hlt).symm)
  exact (cornerStack_eq m _ _ _ hlt).trans
    ((hm ⟨_, _, _, _, i, φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far, hlt⟩).trans
      (cornerStack_eq m φ.face_ne_corner φ.face_ne_far φ.corner_ne_far hlt).symm)

/-- Names that do not see the other tetrahedron have one height on both sides of a face. -/
theorem flagHeight_sheetFlip (g : TetrahedralGluing τ)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hm : ∀ φ, m (g.sheetFlip hx φ) = m φ) (φ : CellFlag x) :
    flagHeight m (g.sheetFlip hx φ) = flagHeight m φ := by
  refine stackHeight_congr fun i hi => ?_
  have hlt : i < arcSum x (φ.tetrahedron, φ.face) φ.corner := lt_of_le_of_lt hi φ.index_lt
  have hlt' : i < arcSum x ((g.sheetFlip hx φ).tetrahedron, (g.sheetFlip hx φ).face)
      (g.sheetFlip hx φ).corner := hx (φ.tetrahedron, φ.face) φ.corner ▸ hlt
  refine (edgeStack_eq_cornerStack m (g.sheetFlip hx φ).edge _ _ _ (i := i) hlt').trans
    (Eq.trans ?_ (edgeStack_eq_cornerStack m φ.edge φ.face _ _ (i := i) hlt).symm)
  exact (cornerStack_eq m _ _ _ hlt').trans
    ((hm ⟨_, _, _, _, i, φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far, hlt⟩).trans
      (cornerStack_eq m φ.face_ne_corner φ.face_ne_far φ.corner_ne_far hlt).symm)

/-- Names that do not see the face at a point: across that side a height stays, or is reversed
with the stack. -/
theorem flagHeight_sideFlip (hm : ∀ φ, m φ.sideFlip = m φ) (φ : CellFlag x) :
    (φ.sideFlip.corner = φ.corner ∧ flagHeight m φ.sideFlip = flagHeight m φ) ∨
      (φ.sideFlip.corner = φ.far ∧ flagHeight m φ.sideFlip + flagHeight m φ =
        2 * Nat.count (fun i => edgeStack m φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
          (edgeCount x φ.edge)) := by
  set o := φ.edge
  set d := fourthCorner φ.face φ.corner φ.far with hd
  have hd' := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have heq : ∀ i, edgeStack m o d hd'.2.1 hd'.2.2 i =
      edgeStack m o φ.face φ.face_ne_corner φ.face_ne_far i := fun i => by
    unfold edgeStack
    split_ifs with h
    · exact (congrArg m (sideFlip_flagAt o φ.face φ.face_ne_corner φ.face_ne_far i h).symm).trans
        (hm _)
    · rfl
  by_cases h : φ.index < arcSum x (φ.tetrahedron, d) φ.corner
  · refine Or.inl ?_
    have hval : φ.sideFlip = ⟨φ.tetrahedron, d, φ.corner, φ.far, φ.index, hd'.2.1, hd'.2.2,
        φ.corner_ne_far, h⟩ := flagAt_of_lt o d _ _ φ.index φ.index_lt_edgeCount h
    rw [hval]
    exact ⟨rfl, stackHeight_congr fun i _ => heq i⟩
  · refine Or.inr ?_
    obtain ⟨h', hval⟩ := flagAt_of_not_lt o d hd'.2.1 hd'.2.2 φ.index φ.index_lt_edgeCount h
    have hlt : φ.index < edgeCount x o := φ.index_lt_edgeCount
    have hval' : φ.sideFlip = ⟨φ.tetrahedron, d, φ.far, φ.corner,
        oppositeIndex (edgeCount x o) φ.index, hd'.2.2, hd'.2.1, φ.corner_ne_far.symm, h'⟩ := hval
    rw [hval']
    refine ⟨rfl, ?_⟩
    show stackHeight (edgeStack m o.reverse d hd'.2.2 hd'.2.1)
      (oppositeIndex (edgeCount x o) φ.index) + stackHeight _ φ.index = _
    have hop := oppositeIndex_lt hlt
    rw [stackHeight_congr (u := edgeStack m o.reverse d hd'.2.2 hd'.2.1)
        (v := reverseStack (edgeStack m o φ.face φ.face_ne_corner φ.face_ne_far) (edgeCount x o))
        fun i hi => by
          rw [edgeStack_reverse m o d hd'.2.1 hd'.2.2 (lt_of_le_of_lt hi hop.1)]
          exact heq _]
    have hrev := stackHeight_reverseStack
      (u := edgeStack m o φ.face φ.face_ne_corner φ.face_ne_far) hop.1
    have hk : edgeCount x o - 1 - oppositeIndex (edgeCount x o) φ.index = φ.index := by
      unfold oppositeIndex
      omega
    rwa [hk] at hrev

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- A naming of the cells of `x`: names of pieces, arcs and points with equal numbers at incident
cells. -/
structure Naming (g : TetrahedralGluing τ)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) where
  /-- The name of the piece of a flag. -/
  piece : CellFlag x → Bool
  /-- The name of the arc of a flag. -/
  arc : CellFlag x → Bool
  /-- The name of the point of a flag. -/
  point : CellFlag x → Bool
  /-- A piece is named once along its arcs. -/
  piece_endFlip : ∀ φ, piece φ.endFlip = piece φ
  /-- A piece is named once round its points. -/
  piece_sideFlip : ∀ φ, piece φ.sideFlip = piece φ
  /-- An arc is named once at both ends. -/
  arc_endFlip : ∀ φ, arc φ.endFlip = arc φ
  /-- An arc is named once on both sides. -/
  arc_sheetFlip : ∀ φ, arc (g.sheetFlip hx φ) = arc φ
  /-- A point is named once in the faces of a tetrahedron. -/
  point_sideFlip : ∀ φ, point φ.sideFlip = point φ
  /-- A point is named once in all tetrahedra. -/
  point_sheetFlip : ∀ φ, point (g.sheetFlip hx φ) = point φ
  /-- At a corner the pieces and the arcs have equal numbers. -/
  balance_corner : ∀ t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
    Nat.count (fun i => cornerStack piece t hab hae hbe i = true) (arcSum x (t, a) b) =
      Nat.count (fun i => cornerStack arc t hab hae hbe i = true) (arcSum x (t, a) b)
  /-- On an edge the arcs and the points have equal numbers. -/
  balance_edge : ∀ (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2),
    Nat.count (fun i => edgeStack arc o c hca hcb i = true) (edgeCount x o) =
      Nat.count (fun i => edgeStack point o c hca hcb i = true) (edgeCount x o)

namespace Naming

variable (N : Naming g hx)

/-- At an edge of a face the pieces and the arcs have equal numbers. -/
theorem count_edgeStack_piece (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) :
    Nat.count (fun i => edgeStack N.piece o c hca hcb i = true) (edgeCount x o) =
      Nat.count (fun i => edgeStack N.arc o c hca hcb i = true) (edgeCount x o) := by
  rw [count_edgeStack, count_edgeStack, N.balance_corner, N.balance_corner]

end Naming

end NormalSurfaces.Haken

/-
The colours and the signed numbers of the points of a regluing.
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TowardName
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Pairing
import Canon.Lemmas.NormalSurfaces.Haken.PartParity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Colours of the points of a regluing

A point of a layer has the colour beyond its sheet, turned round on a flipped copy.  With the turn
of its edge in the face these colours change along every link as a chord turns, so paired points
have opposite signs.  Hence the numbers of points on the edges, counted with signs, are a cocycle.
When it is exact, its potential taken modulo two colours the vertices so that their colours differ
along every edge by the number of points.

## Main definitions

* `NormalSurfaces.Haken.edgeTurn`: the sense of an edge in a face.
* `NormalSurfaces.Haken.Naming.Regluing.segColour`: the signed colour of a segment.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.segColour_endFlip`, `segColour_jump`: the changes along
  links.
* `NormalSurfaces.Haken.Naming.Regluing.exists_nodeColour`: numbers of points, vertex colours.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The sense in which an edge from `a` to `b` runs round the face opposite to `f`. -/
def edgeTurn (f a b : Fin 4) : ZMod 2 :=
  if b = if a + 1 = f then a + 2 else a + 1 then 0 else 1

/-- The two ends of an edge turn oppositely, as do the edges at a corner. -/
theorem edgeTurn_spec : ∀ f a b : Fin 4, f ≠ a → f ≠ b → a ≠ b →
    edgeTurn f b a = edgeTurn f a b + 1 ∧
      edgeTurn f a (fourthCorner f a b) = edgeTurn f a b + 1 ∧
      edgeTurn f b (fourthCorner f a b) = edgeTurn f a b := by
  decide

/-- The other parity has the opposite sign. -/
theorem sideValue_add_one (a : ZMod 2) : sideValue (a + 1) = -sideValue a := by
  revert a
  decide

/-- A sign is odd. -/
theorem intCast_sideValue (a : ZMod 2) : (sideValue a : ZMod 2) = 1 := by
  revert a
  decide

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- From a sheet to the next in a column the colour beyond it, with the turn, changes. -/
theorem upColour_twin {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) :
    upColour u (N.twin p).1 +
        edgeTurn (N.twin p).1.face (N.twin p).1.corner (N.twin p).1.far =
      upColour u p.1 + edgeTurn p.1.face p.1.corner p.1.far + 1 := by
  obtain ⟨φ, v⟩ := p
  dsimp only at hp ⊢
  obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
  · have h := N.index_add_one_lt hp
    rw [N.twin_even hp]
    show upColour u (upperFlag φ h) + _ = _
    simp only [upperTwin]
    rcases upperFlag_cases φ h with ⟨h', e, -⟩ | ⟨-, h', e⟩ <;> rw [e] <;>
      simp only [upColour]
    · push_cast
      ring
    · have hedge : u φ.tetrahedron φ.corner + u φ.tetrahedron φ.far =
          (edgeCount x φ.edge : ZMod 2) := hu.edge φ.edge
      have hop : ((oppositeIndex (edgeCount x φ.edge) (φ.index + 1) + 1 : ℕ) : ZMod 2) +
          (φ.index + 1 : ℕ) = edgeCount x φ.edge := by
        rw [← Nat.cast_add]
        congr 1
        unfold oppositeIndex
        omega
      rw [(edgeTurn_spec _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1]
      revert hedge hop
      generalize ((oppositeIndex (edgeCount x φ.edge) (φ.index + 1) + 1 : ℕ) : ZMod 2) = a
      generalize ((φ.index + 1 : ℕ) : ZMod 2) = b
      generalize (edgeCount x φ.edge : ZMod 2) = w
      generalize u φ.tetrahedron φ.corner = c
      generalize u φ.tetrahedron φ.far = d
      generalize edgeTurn φ.face φ.corner φ.far = t
      revert a b w c d t
      decide
  · rw [N.twin_odd]
    have hpos := N.index_pos hp
    show u φ.tetrahedron φ.corner + ((φ.index - 1 + 1 : ℕ) : ZMod 2) +
        edgeTurn φ.face φ.corner φ.far = upColour u φ + _ + 1
    rw [show φ.index - 1 + 1 = φ.index by omega, upColour, Nat.cast_add, Nat.cast_one]
    generalize (φ.index : ZMod 2) = a
    generalize u φ.tetrahedron φ.corner = c
    generalize edgeTurn φ.face φ.corner φ.far = t
    revert a c t
    decide

namespace Regluing

variable {N} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- The colour beyond a point of a layer, turned round on a flipped copy. -/
def pointColour (ℓ : Bool) (φ : CellFlag x) : ZMod 2 :=
  upColour u φ + if ℓ && R.flip then 1 else 0

/-- The colour of a segment, with the sense of its edge in the face. -/
def segColour (a : Bool × CellFlag x × ℕ) : ZMod 2 :=
  R.pointColour a.1 a.2.1 + edgeTurn a.2.1.face a.2.1.corner a.2.1.far

/-- At a corner the turn changes. -/
theorem segColour_endFlip (ℓ : Bool) (φ : CellFlag x) (h : ℕ) :
    R.segColour (ℓ, φ.endFlip, h) = R.segColour (ℓ, φ, h) + 1 := by
  rw [segColour, segColour, CellFlag.endFlip,
    (edgeTurn_spec _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.1, ← add_assoc]
  rfl

/-- At a jump the sheet changes, and the layers turn round as they change sides. -/
theorem segColour_jump (hu : IsVertexColour g x u) {a b : Bool × CellFlag x × ℕ}
    {p : CellFlag x × ℕ} (hc : CrossesSide p.1 N.arc N.point p.2) (ha : jumpsIn (R.mem a.1) p)
    (hb : jumpsIn (R.mem b.1) (N.twin p))
    (hpa : a.2 = traceSide p (presentSide (R.mem a.1) p))
    (hpb : b.2 = traceSide (N.twin p) (presentSide (R.mem b.1) (N.twin p))) :
    R.segColour b = R.segColour a + 1 +
      (if p.2 < flagHeight N.point p.1 ↔ p.2 < a.2.2 then 1 else 0) +
      if (N.twin p).2 < flagHeight N.point (N.twin p).1 ↔ (N.twin p).2 < b.2.2 then 1 else 0 := by
  classical
  have hp := isTrace_of_crossesSide (a := 1) (b := 2) hc
  have hj := R.junction a.1 b.1 p hp ha hb
  have hf := N.upColour_twin hu hp
  have hA : (p.2 < flagHeight N.point p.1 ↔ p.2 < a.2.2) ↔
      N.IsToward 2 p (presentSide (R.mem a.1) p) := by rw [hpa]; exact Iff.rfl
  have hB : ((N.twin p).2 < flagHeight N.point (N.twin p).1 ↔ (N.twin p).2 < b.2.2) ↔
      N.IsToward 2 p (!presentSide (R.mem b.1) (N.twin p)) := by
    rw [hpb, ← N.isToward_twin 2 hp, Bool.not_not]
    exact Iff.rfl
  have hnot := N.isToward_not 2 p (presentSide (R.mem a.1) p)
  have h₁ : a.2.1 = p.1 := by rw [hpa]; rfl
  have h₂ : b.2.1 = (N.twin p).1 := by rw [hpb]; rfl
  simp only [segColour, pointColour, h₁, h₂, hA, hB, hj]
  revert hnot hf
  generalize N.IsToward 2 p = P
  generalize presentSide (R.mem a.1) p = j
  generalize upColour u (N.twin p).1 = c'
  generalize edgeTurn (N.twin p).1.face (N.twin p).1.corner (N.twin p).1.far = t'
  generalize upColour u p.1 = c
  generalize edgeTurn p.1.face p.1.corner p.1.far = t
  generalize a.1 = ℓ
  generalize b.1 = ℓ'
  generalize R.flip = fl
  intro hf hnot
  obtain rfl : c' = c + t + 1 + t' := by
    clear hnot
    revert hf c' t' c t
    decide
  cases ℓ <;> cases ℓ' <;> cases fl <;> simp [hnot] <;> by_cases hP : P j <;> simp [hP] <;>
    (revert c t t'; decide)

/-- The column of an oriented edge in one of the two faces at it. -/
private def edgeColumn (o : OrientedEdge τ) : Column τ :=
  ⟨o, thirdCorner o.1.2.1 o.1.2.2, (thirdCorner_ne _ _).1, (thirdCorner_ne _ _).2⟩

private theorem edgeColumn_or (C : Column τ) :
    edgeColumn C.edge = C ∨ edgeColumn C.edge = C.side := by
  rcases (by decide : ∀ f a b : Fin 4, a ≠ b → f ≠ a → f ≠ b →
      thirdCorner a b = f ∨ thirdCorner a b = fourthCorner f a b)
    C.face C.edge.1.2.1 C.edge.1.2.2 C.edge.2 C.face_ne_fst C.face_ne_snd with h | h
  · exact Or.inl (Column.ext rfl h)
  · exact Or.inr (Column.ext rfl h)

private theorem sheet_sheet (C : Column τ) : (C.sheet g).sheet g = C := by
  have h₁ := g.partner_partner (C.edge.1.1, C.face)
  have h₂ := g.vertexMap_partner (C.edge.1.1, C.face)
  refine Column.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
    simp [Column.sheet, h₁, h₂]

private theorem side_side (C : Column τ) : C.side.side = C :=
  Column.ext rfl (fourthCorner_fourthCorner C.face C.edge.1.2.1 C.edge.1.2.2).2.1

/-- Whether the edge of a flag is read backwards in a column. -/
private def backwards (C : Column τ) (φ : CellFlag x) : ZMod 2 :=
  if φ.corner = C.edge.1.2.1 then 0 else 1

/-- The sign of a point in a column. -/
private def nodeSign (C : Column τ) (n : R.Node) : ℤ :=
  sideValue (R.pointColour n.1.1 n.1.2 + backwards C n.1.2)

/-- A point is in a column when its flag runs along the edge in the face. -/
theorem inColumn_iff {C : Column τ} {n : R.Node} :
    R.InColumn C n ↔ n.1.2.tetrahedron = C.edge.1.1 ∧ n.1.2.face = C.face ∧
      ((n.1.2.corner = C.edge.1.2.1 ∧ n.1.2.far = C.edge.1.2.2) ∨
        (n.1.2.corner = C.edge.1.2.2 ∧ n.1.2.far = C.edge.1.2.1)) := by
  constructor
  · rintro (h | h)
    · subst h
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have ht := congrArg (fun D : Column τ => D.edge.1) h
      have hf := congrArg Column.face h
      exact ⟨congrArg Prod.fst ht, hf, Or.inr ⟨congrArg (fun y => y.2.1) ht,
        congrArg (fun y => y.2.2) ht⟩⟩
  · rintro ⟨ht, hf, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact Or.inl (Column.ext (Subtype.ext (Prod.ext ht (Prod.ext h₁ h₂))) hf)
    · exact Or.inr (Column.ext (Subtype.ext (Prod.ext ht (Prod.ext h₁ h₂))) hf)

private theorem sidePerm_val (n : R.Node) :
    (R.sidePerm n).1 = (n.1.1, n.1.2.sideFlip) := rfl

private theorem sheetPerm_val (n : R.Node) :
    (R.sheetPerm n).1 = (n.1.1, g.sheetFlip hx n.1.2) := rfl

/-- In a column the sense in the face is the reading with the sense of the column. -/
private theorem backwards_eq {C : Column τ} {n : R.Node} (h : R.InColumn C n) :
    backwards C n.1.2 = edgeTurn n.1.2.face n.1.2.corner n.1.2.far +
      edgeTurn C.face C.edge.1.2.1 C.edge.1.2.2 := by
  obtain ⟨-, hf, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := R.inColumn_iff.1 h
  · rw [backwards, if_pos h₁, hf, h₁, h₂, CharTwo.add_self_eq_zero]
  · rw [backwards, if_neg (h₁.trans_ne C.edge.2.symm), hf, h₁, h₂,
      (edgeTurn_spec _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).1]
    generalize edgeTurn C.face C.edge.1.2.1 C.edge.1.2.2 = t
    revert t
    decide

/-- A point of a column in the other tetrahedron. -/
private theorem sheetPerm_mem {C : Column τ} (hu : IsVertexColour g x u) {n : R.Node}
    (h : R.InColumn C n) :
    R.InColumn (C.sheet g) (R.sheetPerm n) ∧
      R.nodeSign (C.sheet g) (R.sheetPerm n) = R.nodeSign C n := by
  obtain ⟨ht, hf, hc⟩ := R.inColumn_iff.1 h
  have key : (n.1.2.tetrahedron, n.1.2.face) = (C.edge.1.1, C.face) := by rw [ht, hf]
  refine ⟨R.inColumn_iff.2 ⟨?_, ?_, ?_⟩, congrArg sideValue ?_⟩
  · exact congrArg (fun f => (g.partner f).1) key
  · exact congrArg (fun f => (g.partner f).2) key
  · simp only [Column.sheet, ← key]
    exact hc.imp (And.imp (congrArg _) (congrArg _)) (And.imp (congrArg _) (congrArg _))
  · show upColour u (g.sheetFlip hx n.1.2) + _ + backwards (C.sheet g) (g.sheetFlip hx n.1.2) =
      R.pointColour n.1.1 n.1.2 + _
    simp only [upColour, pointColour, backwards, TetrahedralGluing.sheetFlip, Column.sheet, ← key,
      (g.vertexMap _).injective.eq_iff]
    rw [hu.glue (n.1.2.tetrahedron, n.1.2.face) _ n.1.2.face_ne_corner.symm]
    rfl

/-- A point of a column in the other face. -/
private theorem sidePerm_mem {C : Column τ} (hu : IsVertexColour g x u) {n : R.Node}
    (h : R.InColumn C n) :
    R.InColumn C.side (R.sidePerm n) ∧ R.nodeSign C.side (R.sidePerm n) = R.nodeSign C n := by
  obtain ⟨ht, hf, hc⟩ := R.inColumn_iff.1 h
  obtain ⟨⟨ℓ, φ⟩, hn⟩ := n
  dsimp only at ht hf hc
  have hd := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have hface : fourthCorner φ.face φ.corner φ.far = C.side.face := by
    show _ = fourthCorner C.face C.edge.1.2.1 C.edge.1.2.2
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hf, h₁, h₂]
    · rw [hf, h₁, h₂]
      exact (by decide : ∀ f a b : Fin 4, f ≠ a → f ≠ b → a ≠ b →
        fourthCorner f b a = fourthCorner f a b) _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2
  by_cases hlt : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · have hval : φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.corner,
        φ.far, φ.index, hd.2.1, hd.2.2, φ.corner_ne_far, hlt⟩ :=
      flagAt_of_lt φ.edge _ _ _ _ φ.index_lt_edgeCount hlt
    refine ⟨R.inColumn_iff.2 ?_, congrArg sideValue ?_⟩
    · rw [R.sidePerm_val, hval]
      exact ⟨ht, hface, hc⟩
    · rw [R.sidePerm_val, hval]
      rfl
  · obtain ⟨h', hval'⟩ := flagAt_of_not_lt φ.edge (fourthCorner φ.face φ.corner φ.far)
      hd.2.1 hd.2.2 φ.index φ.index_lt_edgeCount hlt
    have hval : φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.far,
        φ.corner, oppositeIndex (edgeCount x φ.edge) φ.index, hd.2.2, hd.2.1,
        φ.corner_ne_far.symm, h'⟩ := hval'
    refine ⟨R.inColumn_iff.2 ?_, congrArg sideValue ?_⟩
    · rw [R.sidePerm_val, hval]
      exact ⟨ht, hface, hc.symm.imp And.symm And.symm⟩
    · rw [R.sidePerm_val, hval]
      have hedge : u φ.tetrahedron φ.corner + u φ.tetrahedron φ.far =
          (edgeCount x φ.edge : ZMod 2) := hu.edge φ.edge
      have hop : ((oppositeIndex (edgeCount x φ.edge) φ.index + 1 : ℕ) : ZMod 2) +
          (φ.index + 1 : ℕ) = edgeCount x φ.edge + 1 := by
        rw [← Nat.cast_add_one, ← Nat.cast_add]
        congr 1
        have := φ.index_lt_edgeCount
        unfold oppositeIndex
        omega
      have hb : (if φ.far = C.edge.1.2.1 then (0 : ZMod 2) else 1) =
          (if φ.corner = C.edge.1.2.1 then 0 else 1) + 1 := by
        rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [if_neg (h₂.trans_ne C.edge.2.symm), if_pos h₁, zero_add]
        · rw [if_pos h₂, if_neg (h₁.trans_ne C.edge.2.symm)]
          rfl
      simp only [pointColour, upColour, backwards]
      erw [hb]
      revert hedge hop
      generalize ((oppositeIndex (edgeCount x φ.edge) φ.index + 1 : ℕ) : ZMod 2) = a
      generalize ((φ.index + 1 : ℕ) : ZMod 2) = b
      generalize (edgeCount x φ.edge : ZMod 2) = w
      generalize u φ.tetrahedron φ.corner = c
      generalize u φ.tetrahedron φ.far = d
      generalize (if φ.corner = C.edge.1.2.1 then (0 : ZMod 2) else 1) = e
      generalize (if ℓ && R.flip then (1 : ZMod 2) else 0) = f
      revert a b w c d e f
      decide

variable [Fintype R.Node]

/-- The points of a column. -/
private noncomputable def columnPoints (C : Column τ) : Finset R.Node :=
  open scoped Classical in Finset.univ.filter (R.InColumn C)

private theorem mem_columnPoints {C : Column τ} {n : R.Node} :
    n ∈ R.columnPoints C ↔ R.InColumn C n := by
  simp [columnPoints]

/-- The signed number of points in a column. -/
private noncomputable def columnSum (C : Column τ) : ℤ :=
  ∑ n ∈ R.columnPoints C, R.nodeSign C n

private theorem columnPoints_side (hu : IsVertexColour g x u) (C : Column τ) :
    (R.columnPoints C.side).card = (R.columnPoints C).card ∧
      R.columnSum C.side = R.columnSum C := by
  have hmem : ∀ n, n ∈ R.columnPoints C ↔ R.sidePerm n ∈ R.columnPoints C.side := fun n => by
    rw [R.mem_columnPoints, R.mem_columnPoints]
    refine ⟨fun h => (R.sidePerm_mem hu h).1, fun h => ?_⟩
    have := (R.sidePerm_mem hu h).1
    rwa [side_side, show R.sidePerm (R.sidePerm n) = n from Subtype.ext <| by
      rw [R.sidePerm_val, R.sidePerm_val]
      exact Prod.ext rfl n.1.2.sideFlip_sideFlip] at this
  exact ⟨(Finset.card_equiv R.sidePerm hmem).symm, (Finset.sum_equiv R.sidePerm hmem fun n hn =>
    ((R.sidePerm_mem hu (R.mem_columnPoints.1 hn)).2).symm).symm⟩

private theorem columnPoints_sheet (hu : IsVertexColour g x u) (C : Column τ) :
    (R.columnPoints (C.sheet g)).card = (R.columnPoints C).card ∧
      R.columnSum (C.sheet g) = R.columnSum C := by
  have hmem : ∀ n, n ∈ R.columnPoints C ↔ R.sheetPerm n ∈ R.columnPoints (C.sheet g) := fun n => by
    rw [R.mem_columnPoints, R.mem_columnPoints]
    refine ⟨fun h => (R.sheetPerm_mem hu h).1, fun h => ?_⟩
    have := (R.sheetPerm_mem hu h).1
    rwa [sheet_sheet, show R.sheetPerm (R.sheetPerm n) = n from Subtype.ext <| by
      rw [R.sheetPerm_val, R.sheetPerm_val]
      exact Prod.ext rfl (g.sheetFlip_sheetFlip hx n.1.2)] at this
  exact ⟨(Finset.card_equiv R.sheetPerm hmem).symm, (Finset.sum_equiv R.sheetPerm hmem fun n hn =>
    ((R.sheetPerm_mem hu (R.mem_columnPoints.1 hn)).2).symm).symm⟩

private theorem columnPoints_edgeColumn (hu : IsVertexColour g x u) (C : Column τ) :
    (R.columnPoints (edgeColumn C.edge)).card = (R.columnPoints C).card ∧
      R.columnSum (edgeColumn C.edge) = R.columnSum C := by
  rcases edgeColumn_or C with h | h <;> rw [h]
  exacts [⟨rfl, rfl⟩, R.columnPoints_side hu C]

private theorem columnPoints_reverse (C : Column τ) :
    (R.columnPoints C.reverse).card = (R.columnPoints C).card ∧
      R.columnSum C.reverse = -R.columnSum C := by
  have hset : R.columnPoints C.reverse = R.columnPoints C := by
    ext n
    rw [R.mem_columnPoints, R.mem_columnPoints]
    exact or_comm
  refine ⟨congrArg Finset.card hset, ?_⟩
  rw [columnSum, columnSum, hset, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [nodeSign, nodeSign, ← sideValue_add_one]
  refine congrArg sideValue ?_
  have hC := R.mem_columnPoints.1 hn
  rw [R.backwards_eq hC, R.backwards_eq (C := C.reverse) (R.mem_columnPoints.1 (hset ▸ hn))]
  show _ + (_ + edgeTurn C.face C.edge.1.2.2 C.edge.1.2.1) = _
  rw [(edgeTurn_spec _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2).1]
  simp only [add_assoc]

omit [Fintype R.Node] in
/-- Paired points have opposite colours. -/
theorem IsPairing.segColour_nodeSeg (hu : IsVertexColour g x u) {e : Perm R.Node}
    (he : R.IsPairing e) (n : R.Node) :
    R.segColour (R.nodeSeg (e n)) = R.segColour (R.nodeSeg n) + 1 :=
  he.apply_nodeSeg (fun _ _ _ _ _ _ => rfl) (fun ℓ φ _ => R.segColour_endFlip ℓ φ _)
    (fun _ _ _ hc ha hb => R.segColour_jump hu hc ha hb rfl rfl) n

/-- **Round a triangle the signed numbers of points cancel**, as paired points have opposite
signs. -/
private theorem columnSum_triangle (hu : IsVertexColour g x u) {e : Perm R.Node}
    (he : R.IsPairing e) {t : τ} {f i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hfi : f ≠ i) (hfj : f ≠ j) (hfk : f ≠ k) :
    R.columnSum ⟨⟨(t, i, j), hij⟩, f, hfi, hfj⟩ + R.columnSum ⟨⟨(t, j, k), hjk⟩, f, hfj, hfk⟩ +
      R.columnSum ⟨⟨(t, k, i), hki⟩, f, hfk, hfi⟩ = 0 := by
  classical
  obtain ⟨hs₁, hs₂⟩ : edgeTurn f k i = edgeTurn f i j ∧ edgeTurn f j k = edgeTurn f i j := by
    have h := edgeTurn_spec f i j hfi hfj hij
    rw [(eq_fourthCorner f i j k hfi hfj hij hfk.symm hki hjk.symm).symm] at h
    refine ⟨?_, h.2.2⟩
    rw [(edgeTurn_spec f i k hfi hfk hki.symm).1, h.2.1]
    generalize edgeTurn f i j = a
    revert a
    decide
  set w : R.Node → ℤ := fun n => sideValue (R.segColour (R.nodeSeg n) + edgeTurn f i j)
  have hsum : ∀ C : Column τ, C.face = f →
      edgeTurn f C.edge.1.2.1 C.edge.1.2.2 = edgeTurn f i j →
      R.columnSum C = ∑ n, if R.InColumn C n then w n else 0 := fun C hCf hCt => by
    rw [← Finset.sum_filter, columnSum]
    refine Finset.sum_congr rfl fun n hn => congrArg sideValue ?_
    rw [R.backwards_eq (R.mem_columnPoints.1 hn), hCf, hCt]
    simp only [segColour, nodeSeg, add_assoc]
  rw [hsum _ rfl rfl, hsum _ rfl hs₂, hsum _ rfl hs₁, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun n _ => ?_).trans
    ((Finset.sum_filter (fun n : R.Node => n.1.2.tetrahedron = t ∧ n.1.2.face = f) w).symm.trans
      (Finset.sum_involution (fun n _ => e n) (fun n _ => ?_) (fun n _ _ => he.ne n)
        (fun n hn => ?_) fun n _ => he.invol n))
  · by_cases h : n.1.2.tetrahedron = t ∧ n.1.2.face = f
    · rw [if_pos h]
      simp only [R.inColumn_iff, h.1, h.2, true_and]
      have h₁ := n.1.2.face_ne_corner
      have h₂ := n.1.2.face_ne_far
      have h₃ := n.1.2.corner_ne_far
      rw [h.2] at h₁ h₂
      generalize w n = v
      generalize n.1.2.corner = p at h₁ h₃ ⊢
      generalize n.1.2.far = q at h₂ h₃ ⊢
      obtain ⟨hp, hq⟩ : (p = i ∨ p = j ∨ p = k) ∧ (q = i ∨ q = j ∨ q = k) := by omega
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        simp_all [Ne.symm hij, Ne.symm hjk, Ne.symm hki]
    · rw [if_neg h]
      have hno : ∀ C : Column τ, C.edge.1.1 = t → C.face = f → ¬ R.InColumn C n :=
        fun C h₁ h₂ hC => h ⟨(R.inColumn_iff.1 hC).1.trans h₁,
          (R.inColumn_iff.1 hC).2.1.trans h₂⟩
      rw [if_neg (hno _ rfl rfl), if_neg (hno _ rfl rfl), if_neg (hno _ rfl rfl), add_zero,
        add_zero]
  · simp only [w, he.segColour_nodeSeg R hu, add_right_comm _ (1 : ZMod 2), sideValue_add_one,
      add_neg_cancel]
  · simpa [he.face_eq R n] using hn

omit [Fintype R.Node] in
/-- **The numbers of points on the edges, and colours of the vertices that differ by them**, when
integer cocycles are exact. -/
theorem exists_nodeColour [Finite τ] (hu : IsVertexColour g x u)
    (hint : ∀ c : τ → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
    {e : Perm R.Node} (he : R.IsPairing e) :
    ∃ (m : OrientedEdge τ → ℕ) (σ : τ → Fin 4 → ZMod 2),
      (∀ C, Nat.card {n // R.InColumn C n} = m C.edge) ∧ (∀ o, m o.reverse = m o) ∧
      (∀ (f : τ × Fin 4) (o o' : OrientedEdge τ), o.1.1 = f.1 → f.2 ≠ o.1.2.1 → f.2 ≠ o.1.2.2 →
        o'.1 = ((g.partner f).1, g.vertexMap f o.1.2.1, g.vertexMap f o.1.2.2) → m o' = m o) ∧
      (∀ f b, b ≠ f.2 → σ (g.partner f).1 (g.vertexMap f b) = σ f.1 b) ∧
      ∀ o : OrientedEdge τ, σ o.1.1 o.1.2.1 + σ o.1.1 o.1.2.2 = m o := by
  classical
  have := Fintype.ofFinite R.Node
  let c : τ → Fin 4 → Fin 4 → ℤ := fun t i j =>
    if h : i = j then 0 else R.columnSum (edgeColumn ⟨(t, i, j), h⟩)
  have hc : ∀ C : Column τ, c C.edge.1.1 C.edge.1.2.1 C.edge.1.2.2 = R.columnSum C := fun C =>
    (dif_neg C.edge.2).trans (R.columnPoints_edgeColumn hu C).2
  have hanti : ∀ t i j, c t i j + c t j i = 0 := fun t i j => by
    by_cases h : i = j
    · simp [c, h]
    · let C : Column τ := edgeColumn ⟨(t, i, j), h⟩
      have h₁ : c t i j = R.columnSum C := hc C
      have h₂ : c t j i = R.columnSum C.reverse := hc C.reverse
      rw [h₁, h₂, (R.columnPoints_reverse C).2, add_neg_cancel]
  have hcocycle : IsEdgeCocycle g c := by
    refine ⟨fun t i j k => ?_, fun f i j hi hj => ?_⟩
    · by_cases hij : i = j
      · simp [c, hij]
      by_cases hjk : j = k
      · simp [c, hjk]
      by_cases hik : i = k
      · subst hik
        rw [hanti]
        simp [c]
      obtain ⟨f, hfi, hfj, hfk⟩ := (by decide :
        ∀ i j k : Fin 4, ∃ f, f ≠ i ∧ f ≠ j ∧ f ≠ k) i j k
      have h₃ : c t i k = -R.columnSum ⟨⟨(t, k, i), Ne.symm hik⟩, f, hfk, hfi⟩ := by
        rw [show c t i k = -c t k i from eq_neg_of_add_eq_zero_left (hanti t i k)]
        exact congrArg Neg.neg (hc ⟨⟨(t, k, i), Ne.symm hik⟩, f, hfk, hfi⟩)
      rw [show c t i j = _ from hc ⟨⟨(t, i, j), hij⟩, f, hfi, hfj⟩,
        show c t j k = _ from hc ⟨⟨(t, j, k), hjk⟩, f, hfj, hfk⟩, h₃, eq_neg_iff_add_eq_zero]
      exact R.columnSum_triangle hu he hij hjk (Ne.symm hik) hfi hfj hfk
    · by_cases hij : i = j
      · simp [c, hij]
      · let C : Column τ := ⟨⟨(f.1, i, j), hij⟩, f.2, hi.symm, hj.symm⟩
        exact (hc (C.sheet g)).trans ((R.columnPoints_sheet hu C).2.trans (hc C).symm)
  obtain ⟨p, hp, hcp⟩ := hint c hcocycle
  refine ⟨fun o => (R.columnPoints (edgeColumn o)).card, fun t i => (p t i : ZMod 2),
    fun C => ?_, fun o => ?_, fun f o o' ht ha hb ho' => ?_, fun f b hb => ?_, fun o => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact ((R.columnPoints_edgeColumn hu C).1.trans (congrArg Finset.card (by
      ext n
      simp [R.mem_columnPoints]))).symm
  · exact (R.columnPoints_edgeColumn hu (edgeColumn o).reverse).1.trans
      (R.columnPoints_reverse (edgeColumn o)).1
  · let C : Column τ := ⟨o, f.2, ha, hb⟩
    have key : (o.1.1, f.2) = f := by rw [ht]
    have hC : o' = (C.sheet g).edge := Subtype.ext <| by
      rw [ho']
      simp only [C, Column.sheet, key]
    show (R.columnPoints (edgeColumn o')).card = _
    rw [hC, (R.columnPoints_edgeColumn hu (C.sheet g)).1, (R.columnPoints_sheet hu C).1]
    exact (R.columnPoints_edgeColumn hu C).1.symm
  · exact congrArg _ (hp f b hb)
  · have h := congrArg (fun z : ℤ => (z : ZMod 2))
      ((hc (edgeColumn o)).symm.trans (hcp _ _ _))
    simp only [columnSum, nodeSign, Int.cast_sum, intCast_sideValue, Finset.sum_const,
      nsmul_eq_mul, mul_one, Int.cast_sub] at h
    rw [h, CharTwo.sub_eq_add]
    exact add_comm _ _

end Regluing

end Naming

end NormalSurfaces.Haken

/-
The flags of the cells of piece coordinates.
-/
import Canon.Lemmas.Combinatorics.FlagSurfaceCover
import Canon.Lemmas.NormalSurface.Gluing.CellCounts

/-!
# Flags of the cells

A flag of the cells that coordinates describe is an arc, seen from one of its two tetrahedra,
with one of its ends: the face `a`, the corner `b` that the arc cuts off, the other corner `e` of
the edge on which the end lies, and the number of the arc.  Changing the end, the face at the
end, and the tetrahedron are three involutions (`TetrahedralGluing.isFlagSurface`).  Their points
are the points on the edges (`TetrahedralGluing.coordinateWeight_eq_numCircles`), their sides
the arcs (`NormalSurface.card_cellFlag`).

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurface

open TetrahedralGluing

/-- The corner other than three given ones. -/
def fourthCorner (a b e : Fin 4) : Fin 4 :=
  2 - a - b - e

/-- The fourth corner is none of the three. -/
theorem fourthCorner_ne : ∀ a b e : Fin 4, a ≠ b → a ≠ e → b ≠ e →
    fourthCorner a b e ≠ a ∧ fourthCorner a b e ≠ b ∧ fourthCorner a b e ≠ e := by
  decide

/-- The fourth corner is the only other one. -/
theorem eq_fourthCorner : ∀ a b e d : Fin 4, a ≠ b → a ≠ e → b ≠ e → d ≠ a → d ≠ b → d ≠ e →
    d = fourthCorner a b e := by
  decide

/-- Taking the fourth corner twice gives the corner back. -/
theorem fourthCorner_fourthCorner : ∀ a b e : Fin 4,
    fourthCorner a b (fourthCorner a b e) = e ∧ fourthCorner (fourthCorner a b e) b e = a ∧
      fourthCorner a b e = fourthCorner a e b := by
  decide

/-- A bijection carries the fourth corner to the fourth corner. -/
theorem map_fourthCorner (σ : Perm (Fin 4)) {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) : σ (fourthCorner a b e) = fourthCorner (σ a) (σ b) (σ e) :=
  have h := fourthCorner_ne a b e hab hae hbe
  eq_fourthCorner _ _ _ _ (σ.injective.ne hab) (σ.injective.ne hae) (σ.injective.ne hbe)
    (σ.injective.ne h.1) (σ.injective.ne h.2.1) (σ.injective.ne h.2.2)

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- A flag of the cells: an arc, seen from a tetrahedron, with one of its ends. -/
@[ext]
structure CellFlag (x : τ × Fin 10 → ℕ) where
  /-- The tetrahedron. -/
  tetrahedron : τ
  /-- The face of the arc. -/
  face : Fin 4
  /-- The corner that the arc cuts off. -/
  corner : Fin 4
  /-- The other corner of the edge with the end. -/
  far : Fin 4
  /-- The number of the arc at its corner. -/
  index : ℕ
  /-- The corner lies in the face. -/
  face_ne_corner : face ≠ corner
  /-- The edge lies in the face. -/
  face_ne_far : face ≠ far
  /-- The edge has two ends. -/
  corner_ne_far : corner ≠ far
  /-- There is such an arc. -/
  index_lt : index < arcSum x (tetrahedron, face) corner

namespace CellFlag

/-- The edge with the end, read from the corner. -/
def edge (φ : CellFlag x) : OrientedEdge τ :=
  ⟨(φ.tetrahedron, φ.corner, φ.far), φ.corner_ne_far⟩

/-- The end is one of the points on its edge. -/
theorem index_lt_edgeCount (φ : CellFlag x) : φ.index < edgeCount x φ.edge := by
  rw [edgeCount_eq x φ.edge (c := φ.face) φ.face_ne_corner φ.face_ne_far]
  exact lt_of_lt_of_le φ.index_lt (Nat.le_add_right _ _)

/-- The other end of the arc. -/
def endFlip (φ : CellFlag x) : CellFlag x where
  tetrahedron := φ.tetrahedron
  face := φ.face
  corner := φ.corner
  far := fourthCorner φ.face φ.corner φ.far
  index := φ.index
  face_ne_corner := φ.face_ne_corner
  face_ne_far := (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1.symm
  corner_ne_far := (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.1.symm
  index_lt := φ.index_lt

end CellFlag

/-- The flag in the face `c` with the point numbered `i` on an edge as its end. -/
def flagAt (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) : CellFlag x :=
  if h : i < arcSum x (o.1.1, c) o.1.2.1 then ⟨o.1.1, c, o.1.2.1, o.1.2.2, i, hca, hcb, o.2, h⟩
  else ⟨o.1.1, c, o.1.2.2, o.1.2.1, oppositeIndex (edgeCount x o) i, hcb, hca, o.2.symm, by
    rw [edgeCount_eq x o hca hcb] at hi ⊢
    unfold oppositeIndex
    omega⟩

/-- The flag at a point whose arc cuts off the first end. -/
theorem flagAt_of_lt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount x o) (h : i < arcSum x (o.1.1, c) o.1.2.1) :
    flagAt x o c hca hcb i hi = ⟨o.1.1, c, o.1.2.1, o.1.2.2, i, hca, hcb, o.2, h⟩ :=
  dif_pos h

/-- The flag at a point whose arc cuts off the second end. -/
theorem flagAt_of_not_lt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount x o) (h : ¬ i < arcSum x (o.1.1, c) o.1.2.1) :
    ∃ h', flagAt x o c hca hcb i hi =
      ⟨o.1.1, c, o.1.2.2, o.1.2.1, oppositeIndex (edgeCount x o) i, hcb, hca, o.2.symm, h'⟩ :=
  ⟨_, dif_neg h⟩

/-- The face of the flag at a point. -/
theorem flagAt_face (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount x o) : (flagAt x o c hca hcb i hi).face = c := by
  unfold flagAt
  split_ifs <;> rfl

/-- Numbers counted from the two ends. -/
theorem oppositeIndex_lt {w i : ℕ} (h : i < w) :
    oppositeIndex w i < w ∧ oppositeIndex w (oppositeIndex w i) = i := by
  unfold oppositeIndex
  omega

/-- Reading the edge backwards gives the same flag. -/
theorem flagAt_reverse (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (i : ℕ) (hi : i < edgeCount x o) :
    flagAt x o.reverse c hcb hca (oppositeIndex (edgeCount x o) i)
      (by rw [edgeCount_reverse]; exact (oppositeIndex_lt hi).1) = flagAt x o c hca hcb i hi := by
  have hw := edgeCount_eq x o hca hcb
  have hr := edgeCount_reverse x o
  have hinv := (oppositeIndex_lt hi).2
  by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
  · have hneg : ¬ oppositeIndex (edgeCount x o) i <
        arcSum x (o.reverse.1.1, c) o.reverse.1.2.1 := by
      change ¬ _ < arcSum x (o.1.1, c) o.1.2.2
      unfold oppositeIndex
      omega
    obtain ⟨h', e⟩ := flagAt_of_not_lt o.reverse c hcb hca _
      (hr.symm ▸ (oppositeIndex_lt hi).1) hneg
    rw [e, flagAt_of_lt o c hca hcb i hi h]
    refine CellFlag.ext rfl rfl rfl rfl ?_
    change oppositeIndex (edgeCount x o.reverse) _ = i
    rw [hr, hinv]
  · have hpos : oppositeIndex (edgeCount x o) i <
        arcSum x (o.reverse.1.1, c) o.reverse.1.2.1 := by
      change _ < arcSum x (o.1.1, c) o.1.2.2
      unfold oppositeIndex
      omega
    obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    rw [e, flagAt_of_lt o.reverse c hcb hca _ _ hpos]
    rfl

/-- A flag is the flag at its end in its face. -/
theorem CellFlag.flagAt_edge (φ : CellFlag x) :
    flagAt x φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index φ.index_lt_edgeCount = φ :=
  flagAt_of_lt _ _ _ _ _ _ φ.index_lt

/-- The other face at the end, in the same tetrahedron. -/
def CellFlag.sideFlip (φ : CellFlag x) : CellFlag x :=
  flagAt x φ.edge (fourthCorner φ.face φ.corner φ.far)
    (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.1
    (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.2
    φ.index φ.index_lt_edgeCount

/-- The two flags at a point in a tetrahedron. -/
theorem sideFlip_flagAt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) :
    (flagAt x o c hca hcb i hi).sideFlip = flagAt x o (fourthCorner c o.1.2.1 o.1.2.2)
      (fourthCorner_ne _ _ _ hca hcb o.2).2.1 (fourthCorner_ne _ _ _ hca hcb o.2).2.2 i hi := by
  by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt o c hca hcb i hi h]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    rw [e, ← flagAt_reverse o (fourthCorner c o.1.2.1 o.1.2.2)]
    simp only [CellFlag.sideFlip, (fourthCorner_fourthCorner c o.1.2.2 o.1.2.1).2.2]
    rfl

/-- Changing the face at the end twice does nothing. -/
theorem CellFlag.sideFlip_sideFlip (φ : CellFlag x) : φ.sideFlip.sideFlip = φ := by
  conv_rhs => rw [← φ.flagAt_edge]
  refine (sideFlip_flagAt φ.edge _ _ _ φ.index φ.index_lt_edgeCount).trans ?_
  simp only [CellFlag.edge, (fourthCorner_fourthCorner φ.face φ.corner φ.far).2.1]

/-- The flags are finitely many. -/
def cellFlagEquiv (x : τ × Fin 10 → ℕ) : CellFlag x ≃
    Σ p : {p : τ × Fin 4 × Fin 4 × Fin 4 // p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2},
      Fin (arcSum x (p.1.1, p.1.2.1) p.1.2.2.1) where
  toFun φ := ⟨⟨(φ.tetrahedron, φ.face, φ.corner, φ.far), φ.face_ne_corner, φ.face_ne_far,
    φ.corner_ne_far⟩, ⟨φ.index, φ.index_lt⟩⟩
  invFun q := ⟨q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2, q.2.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2,
    q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite τ] : Finite (CellFlag x) :=
  Finite.of_equiv _ (cellFlagEquiv x).symm

/-- **An arc gives two flags in each of its tetrahedra.** -/
theorem card_cellFlag [Fintype τ] (x : τ × Fin 10 → ℕ) :
    Nat.card (CellFlag x) = 2 * ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
  classical
  have hnum : ∀ a b : Fin 4, a ≠ b →
      (Finset.univ.filter fun e => a ≠ b ∧ a ≠ e ∧ b ≠ e).card = 2 := by
    decide
  rw [Nat.card_congr (cellFlagEquiv x), Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : τ × Fin 4 × Fin 4 × Fin 4 =>
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) (by simp)
    (fun p => arcSum x (p.1, p.2.1) p.2.2.1), Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp [arcSum_self]
  · rw [← Finset.sum_filter, Finset.sum_const, hnum a b hab, smul_eq_mul]

end NormalSurface

namespace TetrahedralGluing

open NormalSurface FlagSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x : τ × Fin 10 → ℕ}

/-- The same arc seen from the tetrahedron on the other side. -/
def sheetFlip (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (φ : CellFlag x) : CellFlag x where
  tetrahedron := (g.partner (φ.tetrahedron, φ.face)).1
  face := (g.partner (φ.tetrahedron, φ.face)).2
  corner := g.vertexMap (φ.tetrahedron, φ.face) φ.corner
  far := g.vertexMap (φ.tetrahedron, φ.face) φ.far
  index := φ.index
  face_ne_corner := g.vertexMap_self (φ.tetrahedron, φ.face) ▸
    (g.vertexMap _).injective.ne φ.face_ne_corner
  face_ne_far := g.vertexMap_self (φ.tetrahedron, φ.face) ▸
    (g.vertexMap _).injective.ne φ.face_ne_far
  corner_ne_far := (g.vertexMap _).injective.ne φ.corner_ne_far
  index_lt := hx (φ.tetrahedron, φ.face) φ.corner ▸ φ.index_lt

variable (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))

/-- Changing the tetrahedron twice does nothing. -/
theorem sheetFlip_sheetFlip (φ : CellFlag x) : g.sheetFlip hx (g.sheetFlip hx φ) = φ := by
  have h1 := g.partner_partner (φ.tetrahedron, φ.face)
  have h2 := g.vertexMap_partner (φ.tetrahedron, φ.face)
  ext <;> simp [sheetFlip, h1, h2]

/-- The end of a flag lies on one edge in both tetrahedra. -/
theorem edgeClass_sheetFlip (φ : CellFlag x) :
    g.edgeClass (g.sheetFlip hx φ).edge = g.edgeClass φ.edge :=
  Subtype.ext (g.endPair_map φ.face_ne_corner φ.face_ne_far)

/-- The three involutions of the flags. -/
def endPerm (x : τ × Fin 10 → ℕ) : Perm (CellFlag x) :=
  Function.Involutive.toPerm CellFlag.endFlip fun φ => by
    ext <;> simp [CellFlag.endFlip, (fourthCorner_fourthCorner φ.face φ.corner φ.far).1]

/-- The change of the face at the end. -/
def sidePerm (x : τ × Fin 10 → ℕ) : Perm (CellFlag x) :=
  Function.Involutive.toPerm CellFlag.sideFlip CellFlag.sideFlip_sideFlip

/-- The change of the tetrahedron. -/
def sheetPerm : Perm (CellFlag x) :=
  Function.Involutive.toPerm (g.sheetFlip hx) (g.sheetFlip_sheetFlip hx)

/-- The change of the end, applied. -/
@[simp]
theorem endPerm_apply (φ : CellFlag x) : endPerm x φ = φ.endFlip := rfl

/-- The change of the face, applied. -/
@[simp]
theorem sidePerm_apply (φ : CellFlag x) : sidePerm x φ = φ.sideFlip := rfl

/-- The change of the tetrahedron, applied. -/
@[simp]
theorem sheetPerm_apply (φ : CellFlag x) : g.sheetPerm hx φ = g.sheetFlip hx φ := rfl

/-- **The flags of the cells are those of a closed surface.** -/
theorem isFlagSurface : IsFlagSurface (endPerm x) (sidePerm x) (g.sheetPerm hx) where
  invol₀ φ := Function.Involutive.toPerm_involutive _ φ
  invol₁ φ := φ.sideFlip_sideFlip
  invol₂ φ := g.sheetFlip_sheetFlip hx φ
  ne₀ φ h := by
    rw [endPerm_apply] at h
    exact (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.2
      (congrArg CellFlag.far h)
  ne₁ φ h := by
    rw [sidePerm_apply] at h
    exact (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1
      ((flagAt_face ..).symm.trans (congrArg CellFlag.face h))
  ne₂ φ h := by
    rw [sheetPerm_apply] at h
    exact g.partner_ne (φ.tetrahedron, φ.face)
      (Prod.ext (congrArg CellFlag.tetrahedron h) (congrArg CellFlag.face h))
  comm φ := by
    simp only [endPerm_apply, sheetPerm_apply]
    ext <;> simp only [CellFlag.endFlip, sheetFlip]
    rw [map_fourthCorner _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far,
      g.vertexMap_self (φ.tetrahedron, φ.face)]
  ne₀₂ φ h := by
    rw [endPerm_apply, sheetPerm_apply] at h
    exact g.partner_ne (φ.tetrahedron, φ.face)
      (Prod.ext (congrArg CellFlag.tetrahedron h).symm (congrArg CellFlag.face h).symm)

/-- The flags at one point of a tetrahedron are joined. -/
theorem circle_flagAt (o : OrientedEdge τ) {c c' : Fin 4} (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (hca' : c' ≠ o.1.2.1) (hcb' : c' ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) :
    circleSetoid (sidePerm x) (g.sheetPerm hx) (flagAt x o c hca hcb i hi)
      (flagAt x o c' hca' hcb' i hi) := by
  by_cases h : c' = c
  · subst h
    exact Setoid.refl' _ _
  · obtain rfl := eq_fourthCorner _ _ _ c' hca hcb o.2 h hca' hcb'
    exact Relation.EqvGen.rel _ _ (Or.inl (sideFlip_flagAt o c hca hcb i hi).symm)

/-- The flags at one point of a class of edges are joined. -/
theorem circle_flagAt_of_edgeClass_eq {o o' : OrientedEdge τ}
    (h : g.edgeClass o = g.edgeClass o') {c c' : Fin 4} (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2)
    (hca' : c' ≠ o'.1.2.1) (hcb' : c' ≠ o'.1.2.2) (i : ℕ) (hi : i < edgeCount x o)
    (hi' : i < edgeCount x o') :
    circleSetoid (sidePerm x) (g.sheetPerm hx) (flagAt x o c hca hcb i hi)
      (flagAt x o' c' hca' hcb' i hi') := by
  have key : ∀ p p', Relation.EqvGen g.PairGlued p p' → ∀ (hp : p.2.1 ≠ p.2.2)
      (hp' : p'.2.1 ≠ p'.2.2) c c' hca hcb hca' hcb' hi hi',
      circleSetoid (sidePerm x) (g.sheetPerm hx) (flagAt x ⟨p, hp⟩ c hca hcb i hi)
        (flagAt x ⟨p', hp'⟩ c' hca' hcb' i hi') := by
    intro p p' hpp
    induction hpp with
    | rel p p' hpp =>
      intro hp hp' c c' hca hcb hca' hcb' hi hi'
      obtain ⟨d, hda, hdb, rfl⟩ := hpp
      have hne : ∀ z, d ≠ z → (g.partner (p.1, d)).2 ≠ g.vertexMap (p.1, d) z := fun z hz =>
        g.vertexMap_self (p.1, d) ▸ (g.vertexMap _).injective.ne hz
      refine Setoid.trans' _ (g.circle_flagAt hx ⟨p, hp⟩ hca hcb hda hdb i hi)
        (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ?_))
          (g.circle_flagAt hx ⟨_, hp'⟩ (hne _ hda) (hne _ hdb) hca' hcb' i hi'))
      have hsum := hx (p.1, d) p.2.1
      have hw := g.edgeCount_eq_of_pairGlued hx (o := ⟨p, hp⟩) (o' := ⟨_, hp'⟩) ⟨d, hda, hdb, rfl⟩
      by_cases h : i < arcSum x (p.1, d) p.2.1
      · rw [flagAt_of_lt ⟨p, hp⟩ d hda hdb i hi h, flagAt_of_lt ⟨_, hp'⟩ _ _ _ i hi' (hsum ▸ h)]
        rfl
      · obtain ⟨h₁, e₁⟩ := flagAt_of_not_lt ⟨p, hp⟩ d hda hdb i hi h
        obtain ⟨h₂, e₂⟩ := flagAt_of_not_lt ⟨_, hp'⟩ _ (hne _ hda) (hne _ hdb) i hi' (hsum ▸ h)
        rw [e₁, e₂]
        simp only [← hw]
        rfl
    | refl p =>
      exact fun hp _ c c' hca hcb hca' hcb' hi _ =>
        g.circle_flagAt hx ⟨p, hp⟩ hca hcb hca' hcb' i hi
    | symm p p' _ ih =>
      exact fun hp hp' c c' hca hcb hca' hcb' hi hi' =>
        Setoid.symm' _ (ih hp' hp c' c hca' hcb' hca hcb hi' hi)
    | trans p q r hpq _ ih ih' =>
      intro hp hr c c' hca hcb hca' hcb' hi hi'
      have hq : q.2.1 ≠ q.2.2 :=
        mt (g.isVertexPair_iff_of_eq (Quot.eqvGen_sound hpq)).2 hp
      have hiq : i < edgeCount x ⟨q, hq⟩ :=
        g.edgeCount_eq_of_edgeClass_eq hx (o := ⟨p, hp⟩) (o' := ⟨q, hq⟩)
          (Subtype.ext (Quot.eqvGen_sound hpq)) ▸ hi
      have hd := thirdCorner_ne q.2.1 q.2.2
      exact Setoid.trans' _ (ih hp hq c _ hca hcb hd.1 hd.2 hi hiq)
        (ih' hq hr _ c' hd.1 hd.2 hca' hcb' hiq hi')
  exact key _ _ (Quot.eqvGen_exact (congrArg Subtype.val h)) o.2 o'.2 c c' hca hcb hca' hcb' hi hi'

/-- The two readings of the end of a flag. -/
def pointReadings (φ : CellFlag x) : Sym2 (g.EdgeClass × ℕ) :=
  s((g.edgeClass φ.edge, φ.index),
    (g.reverseClass (g.edgeClass φ.edge), oppositeIndex (edgeCount x φ.edge) φ.index))

/-- The readings of the flag at a point. -/
theorem pointReadings_flagAt (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount x o) :
    g.pointReadings (flagAt x o c hca hcb i hi) = s((g.edgeClass o, i),
      (g.reverseClass (g.edgeClass o), oppositeIndex (edgeCount x o) i)) := by
  by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt o c hca hcb i hi h]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
    rw [e]
    change s((g.edgeClass o.reverse, oppositeIndex (edgeCount x o) i),
      (g.reverseClass (g.edgeClass o.reverse),
        oppositeIndex (edgeCount x o.reverse) (oppositeIndex (edgeCount x o) i))) = _
    rw [edgeCount_reverse, (oppositeIndex_lt hi).2]
    exact Sym2.eq_swap

/-- The readings are the same on the flags of one point. -/
theorem pointReadings_eq_of_circle {φ ψ : CellFlag x}
    (h : circleSetoid (sidePerm x) (g.sheetPerm hx) φ ψ) :
    g.pointReadings φ = g.pointReadings ψ := by
  have hle : circleSetoid (sidePerm x) (g.sheetPerm hx) ≤ Setoid.ker g.pointReadings :=
    circleSetoid_le (fun φ => Setoid.ker_def.2
        ((g.pointReadings_flagAt φ.edge _ _ _ φ.index φ.index_lt_edgeCount).symm :
          g.pointReadings φ = g.pointReadings φ.sideFlip))
      fun φ => Setoid.ker_def.2 <| by
        rw [pointReadings, pointReadings, sheetPerm_apply, g.edgeClass_sheetFlip hx,
          g.edgeCount_eq_of_edgeClass_eq hx (g.edgeClass_sheetFlip hx φ)]
        rfl
  exact hle h

/-- **The points are the classes of the flags.** -/
theorem coordinateWeight_eq_numCircles [Fintype τ] (hrev : g.HasNoReversedEdge) :
    g.coordinateWeight x = numCircles (sidePerm x) (g.sheetPerm hx) := by
  classical
  let _ := Fintype.ofFinite g.EdgeClass
  let _ := Fintype.ofFinite (Quotient (circleSetoid (sidePerm x) (g.sheetPerm hx)))
  let n (C : g.EdgeClass) : ℕ := edgeCount x (g.exists_edgeClass C).choose
  have hn : ∀ o, n (g.edgeClass o) = edgeCount x o := fun o =>
    g.edgeCount_eq_of_edgeClass_eq hx (g.exists_edgeClass (g.edgeClass o)).choose_spec
  have hnR : ∀ C, n (g.reverseClass C) = n C := fun C => by
    obtain ⟨o, rfl⟩ := g.exists_edgeClass C
    rw [reverseClass_edgeClass, hn, hn, edgeCount_reverse]
  let e : (Σ C, Fin (n C)) ≃ {q : g.EdgeClass × ℕ // q.2 < n q.1} :=
    { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype {q : g.EdgeClass × ℕ // q.2 < n q.1} := Fintype.ofEquiv _ e
  let ι : {q : g.EdgeClass × ℕ // q.2 < n q.1} → {q : g.EdgeClass × ℕ // q.2 < n q.1} :=
    fun q => ⟨(g.reverseClass q.1.1, oppositeIndex (n q.1.1) q.1.2),
      (hnR q.1.1).symm ▸ (oppositeIndex_lt q.2).1⟩
  let F : {q : g.EdgeClass × ℕ // q.2 < n q.1} →
      Quotient (circleSetoid (sidePerm x) (g.sheetPerm hx)) := fun q =>
    Quotient.mk _ (flagAt x (g.exists_edgeClass q.1.1).choose _ (thirdCorner_ne _ _).1
      (thirdCorner_ne _ _).2 q.1.2 q.2)
  have hF : ∀ (o : OrientedEdge τ) (c : Fin 4) hca hcb i hi
      (q : {q : g.EdgeClass × ℕ // q.2 < n q.1}),
      q.1 = (g.edgeClass o, i) → F q = Quotient.mk _ (flagAt x o c hca hcb i hi) := by
    rintro o c hca hcb i hi ⟨q, hq⟩ rfl
    exact Quotient.sound (g.circle_flagAt_of_edgeClass_eq hx
      (g.exists_edgeClass (g.edgeClass o)).choose_spec _ _ hca hcb i _ hi)
  have hne : ∀ q, ι q ≠ q := fun q h => by
    obtain ⟨⟨⟨t, a, b⟩, hab⟩, ho⟩ := g.exists_edgeClass q.1.1
    have h' : g.reverseClass q.1.1 = q.1.1 := congrArg (fun z => z.1.1) h
    rw [← ho] at h'
    exact hrev t a b hab (Subtype.ext_iff.1 h').symm
  have hfib : ∀ q ∈ Finset.univ, ∀ q' ∈ Finset.univ, F q' = F q ↔ q' = q ∨ q' = ι q := by
    intro q _ q' _
    constructor
    · intro h
      have h' := g.pointReadings_eq_of_circle hx (Quotient.exact h)
      rw [pointReadings_flagAt, pointReadings_flagAt,
        (g.exists_edgeClass q'.1.1).choose_spec, (g.exists_edgeClass q.1.1).choose_spec] at h'
      rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h1)
    · rintro (rfl | rfl)
      · rfl
      · refine Eq.trans ?_ (congrArg (Quotient.mk _) (flagAt_reverse _ _ _ _ q.1.2 q.2))
        refine hF _ _ _ _ _ _ _ (Prod.ext ?_ rfl)
        exact (congrArg g.reverseClass (g.exists_edgeClass q.1.1).choose_spec.symm).trans
          (g.reverseClass_edgeClass _)
  have hsurj : Finset.univ.image F = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun Q => ?_
    induction Q using Quotient.inductionOn with
    | _ φ =>
      refine Finset.mem_image.2 ⟨⟨(g.edgeClass φ.edge, φ.index),
        (hn φ.edge).symm ▸ φ.index_lt_edgeCount⟩, Finset.mem_univ _, ?_⟩
      rw [hF φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index φ.index_lt_edgeCount _ rfl,
        φ.flagAt_edge]
  have h := card_add_card_fixed Finset.univ ι (fun _ _ => Finset.mem_univ _) F hfib
  rw [Finset.filter_eq_empty_iff.2 fun q _ => hne q, Finset.card_empty, add_zero, hsurj,
    Finset.card_univ, Finset.card_univ, Fintype.card_congr e.symm, Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  rw [numCircles, Nat.card_eq_fintype_card]
  change (∑ C, n C) / 2 = _
  omega

end TetrahedralGluing

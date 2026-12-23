import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Crossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Winding
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.TypeWebs

/-!
# The two drawings of the intersection of good levels

The arcs in which the good levels of a surgery pair meet are drawn on both levels, with the
meridian discs of radius one half as fat vertices. A longitude of one knot winds about the other as
often as the framing says, so round each vertex the points of the other knot repeat that often, in
circle order. The two drawings are labelled graphs with the same edges, the labels of each being
the vertices of the other and its parities their signs.

## Main definitions

* `Canon.GordonLuecke.pairing`: the two ways to number the ends of the arcs.
* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing`, with its two labelled graphs
  `Drawing.dualMap`, `Drawing.knotMap` and `Drawing.paired`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open PropertyR (SphereGraph mirror)

instance {f : Circle × ℂ → SphereThree} (L : SphereLevel f) : NeZero L.points.card :=
  ⟨L.points_nonempty.card_pos.ne'⟩

instance (S : SurgeryPair) : NeZero S.framing.natAbs :=
  ⟨Int.natAbs_ne_zero.2 S.framing_ne_zero⟩

/-- The label at a position: the point it winds to. -/
def windingLabel (N q : ℕ) : ZMod (N * q) →+* ZMod q := ZMod.castHom (dvd_mul_left q N) (ZMod q)

theorem windingLabel_eq (N q : ℕ) [NeZero N] [NeZero q] (j : ZMod (N * q)) :
    windingLabel N q j = ((j.val : ℤ) : ZMod q) := by
  rw [Int.cast_natCast, ← map_natCast (windingLabel N q) j.val, ZMod.natCast_zmod_val]

theorem periodic_windingLabel (N q : ℕ) :
    Function.Periodic (windingLabel N q) (q : ZMod (N * q)) := fun i => by
  rw [map_add, map_natCast, ZMod.natCast_self, add_zero]

theorem exists_eq_add_of_windingLabel_eq (N q : ℕ) [NeZero N] [NeZero q] {i j : ZMod (N * q)}
    (h : windingLabel N q i = windingLabel N q j) : ∃ k : ℕ, j = i + k • (q : ZMod (N * q)) := by
  have h0 : ((j - i).val : ZMod q) = 0 := by
    rw [← map_natCast (windingLabel N q), ZMod.natCast_zmod_val, map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
  refine ⟨k, ?_⟩
  have h1 := ZMod.natCast_zmod_val (j - i)
  rw [hk, Nat.cast_mul] at h1
  rw [nsmul_eq_mul, ← mul_comm (q : ZMod (N * q)), h1, add_sub_cancel]

section Pairing

variable {Z W : Finset Circle} {a b : ℤ → ℝ} [NeZero Z.card] [NeZero W.card] {n : ℤ}

/-- The pairs of a point `w` of `W` and `u` with `w * u ^ n` in `Z` are those of a point `z` of `Z`
and `u` with `z * u ^ (-n)` in `W`: `z` is `w * u ^ n`. -/
def turnEquiv (Z W : Finset Circle) (n : ℤ) :
    {x : Circle × Circle // x.1 ∈ W ∧ x.1 * x.2 ^ n ∈ Z} ≃
      {x : Circle × Circle // x.1 ∈ Z ∧ x.1 * x.2 ^ (-n) ∈ W} where
  toFun x := ⟨(x.1.1 * x.1.2 ^ n, x.1.2), x.2.2, by simpa using x.2.1⟩
  invFun x := ⟨(x.1.1 * x.1.2 ^ (-n), x.1.2), x.2.2, by simpa using x.2.1⟩
  left_inv x := by simp
  right_inv x := by simp

/-- The positions round the points of `W` paired with those round the points of `Z`, by the point
`u` of the circle that each winds to. -/
def pairing (ha : CircleLift Z a) (hb : CircleLift W b) (hn : n ≠ 0) :
    GraphDart (ZMod W.card) (n.natAbs * Z.card) ≃
      GraphDart (ZMod Z.card) (n.natAbs * W.card) :=
  ((windingEquiv ha hb hn rfl).trans (turnEquiv Z W n)).trans
    (windingEquiv hb ha (neg_ne_zero.2 hn) (Int.natAbs_neg n)).symm

variable (ha : CircleLift Z a) (hb : CircleLift W b) (hn : n ≠ 0)
  (d : GraphDart (ZMod W.card) (n.natAbs * Z.card))

theorem pairing_spec :
    Circle.exp (a (pairing ha hb hn d).1.val) = Circle.exp (a d.2.val) ∧
      windingPoint b (-n) (a (pairing ha hb hn d).1.val) (pairing ha hb hn d).2.val =
        windingPoint a n (b d.1.val) d.2.val := by
  have h := windingEquiv_apply hb ha (neg_ne_zero.2 hn) (Int.natAbs_neg n) (pairing ha hb hn d)
  simp only [pairing, turnEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    windingEquiv_apply, Prod.ext_iff] at h
  exact ⟨h.1.symm.trans (exp_mul_windingPoint_zpow a hn _ _), h.2.symm⟩

theorem pairing_fst : (pairing ha hb hn d).1 = windingLabel n.natAbs Z.card d.2 := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  simpa [ha.exp_eq_iff, windingLabel_eq] using (pairing_spec ha hb hn d).1

theorem windingLabel_pairing_snd :
    windingLabel n.natAbs W.card (pairing ha hb hn d).2 = d.1 := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  obtain ⟨h1, h2⟩ := pairing_spec ha hb hn d
  have e1 := exp_mul_windingPoint_zpow b (neg_ne_zero.2 hn) (a (pairing ha hb hn d).1.val)
    (pairing ha hb hn d).2.val
  rw [h2, h1, ← exp_mul_windingPoint_zpow a hn (b d.1.val) d.2.val, mul_assoc, ← zpow_add,
    add_neg_cancel, zpow_zero, mul_one] at e1
  simpa [hb.exp_eq_iff, windingLabel_eq, eq_comm] using e1

end Pairing

namespace SurgeryPair.GoodLevels

variable {S : SurgeryPair} (L : S.GoodLevels)

/-- The points of the level of the knot, off it, that the map sends to the dual level. -/
def knotZeros : Set Sphere2 :=
  {y | L.level.collar (y, 0) ∉ coreCircle S.tube ∧
    L.dualLevel.side (S.map (L.level.collar (y, 0))) = 0}

/-- The images of these points on the dual level. -/
def dualZeros : Set Sphere2 :=
  {y | ∃ x ∉ coreCircle S.tube, L.level.side x = 0 ∧ S.map x = L.dualLevel.collar (y, 0)}

/-- The two drawings of the arcs. -/
structure Drawing where
  /-- Angles numbering the points of the knot on its level. -/
  knotAngle : ℤ → ℝ
  knot_lift : CircleLift L.level.points knotAngle
  /-- Angles numbering the points of the dual knot on its level. -/
  dualAngle : ℤ → ℝ
  dual_lift : CircleLift L.dualLevel.points dualAngle
  /-- Whether a meridian disc of the knot lies positively in its level. -/
  knotSide : ZMod L.level.points.card → Bool
  /-- Whether a meridian disc of the dual knot lies positively in its level. -/
  dualSide : ZMod L.dualLevel.points.card → Bool
  knotSide_eq_iff : ∀ l l', knotSide l = knotSide l' ↔
    L.level.crossingSign (Circle.exp (knotAngle l.val)) =
      L.level.crossingSign (Circle.exp (knotAngle l'.val))
  dualSide_eq_iff : ∀ i i', dualSide i = dualSide i' ↔
    L.dualLevel.crossingSign (Circle.exp (dualAngle i.val)) =
      L.dualLevel.crossingSign (Circle.exp (dualAngle i'.val))
  /-- The drawing on the level of the knot. -/
  knotDraw : SphereGraph (ZMod L.level.points.card)
    (GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card))
  /-- The drawing on the level of the dual knot. -/
  dualDraw : SphereGraph (ZMod L.dualLevel.points.card)
    (GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card))
  collar_knotDraw : ∀ l, ∀ w ∈ ball (0 : ℂ) 2,
    L.level.collar (knotDraw.chart l (mirror (knotSide l) w), 0) =
      S.tube (Circle.exp (knotAngle l.val), w / 2)
  collar_dualDraw : ∀ i, ∀ w ∈ ball (0 : ℂ) 2,
    L.dualLevel.collar (dualDraw.chart i (mirror (dualSide i) w), 0) =
      S.dualTube (Circle.exp (dualAngle i.val), w / 2)
  base_knotDraw : ∀ d, knotDraw.base d = d.1
  base_dualDraw : ∀ d, dualDraw.base d = d.1
  point_knotDraw : ∀ d, knotDraw.point d = mirror (knotSide d.1)
    (windingPoint dualAngle (-S.framing) (knotAngle d.1.val) d.2.val : ℂ)
  point_dualDraw : ∀ d, dualDraw.point d = mirror (dualSide d.1)
    (windingPoint knotAngle S.framing (dualAngle d.1.val) d.2.val : ℂ)
  rotation_knotDraw : ∀ d, knotDraw.rotation d =
    (d.1, if knotSide d.1 == decide (S.framing < 0) then d.2 + 1 else d.2 - 1)
  rotation_dualDraw : ∀ d, dualDraw.rotation d =
    (d.1, if dualSide d.1 == decide (0 < S.framing) then d.2 + 1 else d.2 - 1)
  flip_pairing : ∀ d, pairing knot_lift dual_lift S.framing_ne_zero (dualDraw.flip d) =
    knotDraw.flip (pairing knot_lift dual_lift S.framing_ne_zero d)
  parity : ∀ d, (dualSide d.1 == knotSide (windingLabel _ _ d.2)) ≠
    (dualSide (dualDraw.flip d).1 == knotSide (windingLabel _ _ (dualDraw.flip d).2))
  arc_notMem : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.level.collar (knotDraw.arc d t, 0) ∉ coreCircle S.tube
  map_arc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    S.map (L.level.collar (knotDraw.arc (pairing knot_lift dual_lift S.framing_ne_zero d) t, 0)) =
      L.dualLevel.collar (dualDraw.arc d t, 0)
  /-- Off the carrier the intersection runs in circles, which stay away from it. -/
  isClosed_knotCircles : IsClosed (L.knotZeros \ knotDraw.carrier)
  isClosed_dualCircles : IsClosed (L.dualZeros \ dualDraw.carrier)

namespace Drawing

variable {L} (D : L.Drawing)

/-- The numbering of the ends of the arcs round the points of the dual knot, changed to that round
the points of the knot. -/
def pair : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card) ≃
    GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card) :=
  pairing D.knot_lift D.dual_lift S.framing_ne_zero

theorem pair_fst (d) : (D.pair d).1 = windingLabel _ _ d.2 := pairing_fst _ _ _ d

theorem windingLabel_pair_snd (d) : windingLabel _ _ (D.pair d).2 = d.1 :=
  windingLabel_pairing_snd _ _ _ d

/-- The sign of a vertex on the dual level. -/
def dualSign (i : ZMod L.dualLevel.points.card) : Bool := D.dualSide i == decide (0 < S.framing)

/-- The sign of a vertex on the level of the knot. -/
def knotSign (l : ZMod L.level.points.card) : Bool := D.knotSide l == decide (S.framing < 0)

theorem dualSign_beq_knotSign (i) (l) :
    (D.dualSign i == D.knotSign l) = !(D.dualSide i == D.knotSide l) := by
  rw [dualSign, knotSign]
  rcases S.framing_ne_zero.lt_or_gt with h | h <;>
    cases D.dualSide i <;> cases D.knotSide l <;> simp [h, h.not_gt]

/-- The labelled graph on the dual level: its labels are the points of the knot. -/
def dualMap : LabelledGraph (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card) where
  edge := D.dualDraw.flip
  edge_edge := D.dualDraw.flip_flip
  edge_ne := D.dualDraw.flip_ne
  sign := D.dualSign
  parity j := D.knotSign (windingLabel _ _ j)
  parity_rule d := by
    simp only [dualSign_beq_knotSign]
    exact fun h => D.parity d (Bool.not_inj h)

/-- The labelled graph on the level of the knot: its labels are the points of the dual knot. -/
def knotMap : LabelledGraph (ZMod L.level.points.card)
    (S.framing.natAbs * L.dualLevel.points.card) where
  edge := D.knotDraw.flip
  edge_edge := D.knotDraw.flip_flip
  edge_ne := D.knotDraw.flip_ne
  sign := D.knotSign
  parity k := D.dualSign (windingLabel _ _ k)
  parity_rule d := by
    obtain ⟨e, rfl⟩ := D.pair.surjective d
    have h : D.knotDraw.flip (D.pair e) = D.pair (D.dualDraw.flip e) := (D.flip_pairing e).symm
    simp only [h, D.pair_fst, D.windingLabel_pair_snd]
    rw [Bool.beq_comm, Bool.beq_comm (a := D.knotSign _)]
    simp only [dualSign_beq_knotSign]
    exact fun h => D.parity e (Bool.not_inj h)

@[simp] theorem dualMap_edge (d) : D.dualMap.edge d = D.dualDraw.flip d := rfl

@[simp] theorem knotMap_edge (d) : D.knotMap.edge d = D.knotDraw.flip d := rfl

@[simp] theorem dualMap_sign (i) : D.dualMap.sign i = D.dualSign i := rfl

@[simp] theorem knotMap_sign (l) : D.knotMap.sign l = D.knotSign l := rfl

theorem before_rotation_dualDraw (d) :
    D.dualMap.before (D.dualDraw.rotation d) = D.dualMap.after d := by
  rw [D.rotation_dualDraw, ← dualSign]
  cases h : D.dualSign d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

theorem before_rotation_knotDraw (d) :
    D.knotMap.before (D.knotDraw.rotation d) = D.knotMap.after d := by
  rw [D.rotation_knotDraw, ← knotSign]
  cases h : D.knotSign d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

/-- The two graphs have the same edges, and the labels of the one on the dual level are the
vertices of the other, each repeated as often as the framing says. -/
def paired : LabelledGraph.Paired D.dualMap D.knotMap where
  dart := D.pair
  dart_edge := D.flip_pairing
  label := windingLabel _ _
  dart_fst := D.pair_fst
  sign_label _ := rfl
  shift := (L.level.points.card : ZMod (S.framing.natAbs * L.level.points.card))
  periodic_label := periodic_windingLabel _ _
  eq_add_of_label_eq _ _ := exists_eq_add_of_windingLabel_eq _ _

theorem card_dual_le : Fintype.card (ZMod L.dualLevel.points.card) ≤
    S.framing.natAbs * L.dualLevel.points.card := by
  rw [ZMod.card]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 S.framing_ne_zero)

end Drawing

end SurgeryPair.GoodLevels

end Canon.GordonLuecke

end

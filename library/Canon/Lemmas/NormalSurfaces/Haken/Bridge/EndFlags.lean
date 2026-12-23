/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurface.Gluing.CellFlags
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.GluedLayouts
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.Lemmas.NormalSurface.Skeleton.Numbering
import Canon.Lemmas.NormalSurfaces.Surface.Corner
import Canon.Lemmas.NormalSurfaces.Surface.LiftedPresentation

/-!
# The ends of the polygons as flags of the cells

A surface with piece coordinates has a lifted presentation by polygons.  An end of a side sits on
an edge of its tetrahedron, at the end of an arc in the face of the side.  So the ends are the
flags of the cells, and the other end of a side, the other side at a corner and the glued end are
the three involutions of the flags.

* `NormalSurfaces.Haken.endLift`: the point of an end in its tetrahedron.
* `NormalSurfaces.Haken.IsFlagPoint`: a point is the end of the arc of a flag.
* `NormalSurfaces.Haken.exists_endFlagEquiv`: the ends are the flags.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ} {ι : Type}
  {P : PolygonPresentation S ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
  {φ : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  {L : τ → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- The point of an end in its tetrahedron. -/
noncomputable def endLift (φ : ι → ℂ → stdSimplex ℝ (Fin 4)) (e : P.Side × Bool) :
    stdSimplex ℝ (Fin 4) :=
  φ e.1.1 (endCentre P e)

/-- A point is the end of the arc of a flag on the edge of the flag. -/
def IsFlagPoint (L : τ → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))) (ψ : CellFlag x)
    (u : stdSimplex ℝ (Fin 4)) : Prop :=
  u ∈ L ψ.tetrahedron ψ.face ψ.corner ψ.index ∩ edgeOf ψ.corner ψ.far

/-- The centre of an end is in the disc. -/
theorem endCentre_mem_closedBall (e : P.Side × Bool) : endCentre P e ∈ closedBall (0 : ℂ) 1 :=
  rim_mem_closedBall _ _

/-- The point of an end is on the edge of the faces of its side and of the other side at it. -/
theorem endLift_eq_zero_iff [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (e : P.Side × Bool) (c : Fin 4) :
    (endLift φ e : Fin 4 → ℝ) c = 0 ↔ c = face e.1 ∨ c = face (cornerSwap P e).1 := by
  have h1 : ∀ s : P.Side, endCentre P (s, true) = rim (P.sides s.1) (s.2 + 1) := fun s => by
    simp [endCentre, turnParam]
  obtain ⟨s, _ | _⟩ := e
  · have e0 : endLift φ ((s, false) : P.Side × Bool) =
        endLift φ ((prevSide P s, true) : P.Side × Bool) := by
      have := endCentre_cornerSwap (P := P) (s, false)
      simp only [cornerSwap, Bool.false_eq_true, if_false] at this
      simp only [endLift, fst_prevSide, this]
    rw [e0, endLift, h1, hlift.corner, next_prevSide]
    simp only [cornerSwap, Bool.false_eq_true, if_false]
    exact or_comm
  · rw [endLift, h1, hlift.corner]
    simp [cornerSwap]

/-- The two sides at a corner are in two faces. -/
theorem face_cornerSwap_ne [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (e : P.Side × Bool) : face (cornerSwap P e).1 ≠ face e.1 := by
  obtain ⟨s, _ | _⟩ := e
  · simp only [cornerSwap, Bool.false_eq_true, if_false]
    have := hlift.face_ne (prevSide P s)
    rwa [next_prevSide] at this
  · simpa [cornerSwap] using (hlift.face_ne s).symm

/-- The points of a side are in its face. -/
theorem lift_mem_faceSet [Fintype ι] (hlift : PresentationLift P tet D φ face) (s : P.Side)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    φ s.1 (rim (P.sides s.1) (s.2 + v)) ∈ faceSet (face s) := by
  show (_ : Fin 4 → ℝ) (face s) = 0
  rcases eq_or_lt_of_le hv.1 with rfl | h0
  · simpa [endLift, endCentre, turnParam] using
      (endLift_eq_zero_iff hlift (s, false) (face s)).2 (Or.inl rfl)
  rcases eq_or_lt_of_le hv.2 with rfl | h1
  · exact (hlift.corner s _).2 (Or.inl rfl)
  · exact (hlift.side s v ⟨h0, h1⟩ _).2 rfl

/-- A point of an edge between two corners is zero at the other two. -/
theorem edge_corners : ∀ a d : Fin 4, a ≠ d →
    ∃ p q, p ≠ a ∧ q ≠ a ∧ p ≠ d ∧ q ≠ d ∧ p ≠ q ∧ ∀ c, c ≠ p → c ≠ q → c = a ∨ c = d := by
  decide

/-- The point of the other end of a glued side is the mate. -/
theorem endLift_glueEnd (hlift : PresentationLift P tet D φ face) (e : P.Side × Bool) :
    endLift φ (glueEnd P univ e) =
      relabelPoint (g.vertexMap (tet e.1.1, face e.1))⁻¹ (endLift φ e) := by
  obtain ⟨s, b⟩ := e
  rw [glueEnd_of_mem (mem_univ _)]
  have hrel := hlift.partner_point s (turnParam b 0)
    (turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one))
  rw [turnParam_turnParam] at hrel
  simp only [endLift, endCentre]
  rw [Bool.xor_comm b]
  exact hrel

section Points

variable (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))

include hL in
/-- A point in two arcs of one face is in one. -/
theorem eq_of_mem_layout {t : τ} {a b b' : Fin 4} {i i' : ℕ} (hi : i < arcSum x (t, a) b)
    (hi' : i' < arcSum x (t, a) b') {u : stdSimplex ℝ (Fin 4)} (hu : u ∈ L t a b i)
    (hu' : u ∈ L t a b' i') : b' = b ∧ i' = i := by
  by_contra hne
  exact Set.disjoint_left.1 ((hL t a).disjoint b i hi b' i' hi' fun e =>
    hne ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩) hu hu'

include hL in
/-- A point at the other end of the edge from `b` is counted backwards. -/
theorem add_ncard_nearer {t : τ} {a b c : Fin 4} (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    {j : ℕ} (hj : j < arcSum x (t, a) c) {u : stdSimplex ℝ (Fin 4)}
    (hu : u ∈ L t a c j ∩ edgeOf b c) :
    {y ∈ layoutUnion (fun b => arcSum x (t, a) b) (L t a) ∩ edgeOf b c |
      (y : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c}.ncard + j + 1 =
      arcSum x (t, a) b + arcSum x (t, a) c := by
  set E := layoutUnion (fun b => arcSum x (t, a) b) (L t a) ∩ edgeOf b c with hE
  have hfin : E.Finite := (hL t a).finite_inter_edgeOf hba hca hcb
  have hEc : E.ncard = arcSum x (t, a) b + arcSum x (t, a) c := by
    have := (hL t a).encard_inter_edgeOf hba hca hcb
    rw [← hfin.cast_ncard_eq] at this
    exact_mod_cast this
  have hu' : u ∈ E := ⟨mem_layoutUnion.2 ⟨c, j, hj, hu.1⟩, hu.2⟩
  have hA : {y ∈ E | (y : Fin 4 → ℝ) b < (u : Fin 4 → ℝ) b}.ncard = j := by
    have := (hL t a).ncard_nearer (b := c) (c := b) hcb.symm hba hj
      (x := u) (by rw [edgeOf_comm]; exact hu)
    rwa [edgeOf_comm c b] at this
  have hsplit : E = insert u ({y ∈ E | (y : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c} ∪
      {y ∈ E | (y : Fin 4 → ℝ) b < (u : Fin 4 → ℝ) b}) := by
    refine Subset.antisymm (fun y hy => ?_) (insert_subset hu' (union_subset (sep_subset _ _)
      (sep_subset _ _)))
    rcases lt_trichotomy ((y : Fin 4 → ℝ) c) ((u : Fin 4 → ℝ) c) with h | h | h
    · exact Or.inr (Or.inl ⟨hy, h⟩)
    · exact Or.inl (injOn_edge hcb.symm hy.2 hu.2 h)
    · refine Or.inr (Or.inr ⟨hy, ?_⟩)
      rw [coord_right_of_mem_edgeOf hcb.symm hy.2, coord_right_of_mem_edgeOf hcb.symm hu.2] at h
      linarith
  rw [← hEc]
  conv_rhs => rw [hsplit]
  rw [ncard_insert_of_notMem ?_ ((hfin.sep _).union (hfin.sep _)),
    ncard_union_eq ?_ (hfin.sep _) (hfin.sep _), hA]
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 := hy.2
    have h2 := hy'.2
    rw [coord_right_of_mem_edgeOf hcb.symm hy.1.2, coord_right_of_mem_edgeOf hcb.symm hu.2] at h1
    linarith
  · simp only [mem_union, mem_ofPred_eq, lt_self_iff_false, and_false, or_self, not_false_eq_true]

include hL in
/-- The point of a flag at the same point in the other face is that of the flipped flag. -/
theorem eq_sideFlip_of_isFlagPoint
    (hLU : ∀ t a, layoutUnion (fun b => arcSum x (t, a) b) (L t a) =
      g.tetrahedronPart t S ∩ faceSet a)
    {ψ ψ' : CellFlag x} {u : stdSimplex ℝ (Fin 4)} (hu : IsFlagPoint L ψ u)
    (hu' : IsFlagPoint L ψ' u) (ht : ψ'.tetrahedron = ψ.tetrahedron)
    (hf : ψ'.face = fourthCorner ψ.face ψ.corner ψ.far)
    (hsupp : (ψ'.corner = ψ.corner ∧ ψ'.far = ψ.far) ∨
      (ψ'.corner = ψ.far ∧ ψ'.far = ψ.corner)) :
    ψ' = ψ.sideFlip := by
  obtain ⟨t, a, b, c, i, hab, hac, hbc, hi⟩ := ψ
  obtain ⟨t', d, b', c', j, hdb', hdc', hbc', hj⟩ := ψ'
  dsimp only [IsFlagPoint] at hu hu' ht hf hsupp
  subst ht hf
  obtain ⟨hda, hdb, hdc⟩ := fourthCorner_ne a b c hab hac hbc
  set d := fourthCorner a b c with hd
  set o : OrientedEdge τ := ⟨(t', b, c), hbc⟩
  have hio : i < edgeCount x o := by
    rw [edgeCount_eq x o (c := a) hab hac]
    exact lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hflip : (CellFlag.mk t' a b c i hab hac hbc hi).sideFlip =
      flagAt x o d hdb hdc i hio := rfl
  rw [hflip]
  have hE : ∀ e : Fin 4, e ≠ b → e ≠ c →
      layoutUnion (fun b => arcSum x (t', e) b) (L t' e) ∩ edgeOf b c =
        g.tetrahedronPart t' S ∩ edgeOf b c := fun e heb hec => by
    rw [hLU, inter_assoc, inter_eq_self_of_subset_right
      (edgeOf_subset_faceSet heb.symm hec.symm)]
  have hrank := (hL t' a).ncard_nearer hbc.symm hac.symm hi hu
  rw [hE a hab hac, ← hE d hdb hdc] at hrank
  rcases hsupp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(hL t' d).ncard_nearer hbc.symm hdc.symm hj hu'] at hrank
    subst hrank
    exact (flagAt_of_lt o d hdb hdc j hio hj).symm
  · have hux : u ∈ L t' d b' j ∩ edgeOf c' b' := by rwa [edgeOf_comm]
    have hadd := add_ncard_nearer hL hdb.symm hdc.symm hbc.symm hj hux
    have hle := (hL t' d).le_ncard_nearer hbc.symm hj
      ((hL t' d).finite_inter_edgeOf hdb.symm hdc.symm hbc.symm) hux
    rw [hrank] at hadd hle
    have hnlt : ¬ i < arcSum x (t', d) c' := not_lt.2 hle
    obtain ⟨h', e⟩ := flagAt_of_not_lt o d hdb hdc i hio hnlt
    rw [e]
    refine CellFlag.ext rfl rfl rfl rfl ?_
    show j = oppositeIndex (edgeCount x o) i
    rw [edgeCount_eq x o hdb hdc]
    change j = oppositeIndex (arcSum x (t', d) c' + arcSum x (t', d) b') i
    unfold oppositeIndex
    omega

include hL in
/-- An end has a flag with its point. -/
theorem exists_isFlagPoint [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (hLU : ∀ t a, layoutUnion (fun b => arcSum x (t, a) b) (L t a) =
      g.tetrahedronPart t S ∩ faceSet a) (e : P.Side × Bool) :
    ∃ ψ : CellFlag x, ψ.tetrahedron = tet e.1.1 ∧ ψ.face = face e.1 ∧
      IsFlagPoint L ψ (endLift φ e) := by
  have hz := endLift_eq_zero_iff hlift e
  set a := face e.1
  set d := face (cornerSwap P e).1
  have hfs : endLift φ e ∈ faceSet a := (hz a).2 (Or.inl rfl)
  obtain ⟨b, i, hi, hbi⟩ := mem_layoutUnion.1
    ((hLU (tet e.1.1) a).superset ⟨(hpart _ _).2 ⟨e.1.1, rfl, hlift.image_eq e.1.1 ▸
      mem_image_of_mem _ (endCentre_mem_closedBall e)⟩, hfs⟩)
  obtain ⟨p, q, hpa, hqa, hpd, hqd, hpq, hall⟩ :=
    edge_corners a d (face_cornerSwap_ne hlift e).symm
  have hedge : endLift φ e ∈ edgeOf p q := fun j hjp hjq => (hz j).2 (hall j hjp hjq)
  rcases (hL _ a).corner_of_mem_edgeOf hi hbi hedge with rfl | rfl
  · exact ⟨⟨tet e.1.1, a, b, q, i, hpa.symm, hqa.symm, hpq, hi⟩, rfl, rfl, hbi, hedge⟩
  · exact ⟨⟨tet e.1.1, a, b, p, i, hqa.symm, hpa.symm, hpq.symm, hi⟩, rfl, rfl, hbi,
      by rw [edgeOf_comm]; exact hedge⟩

include hL in
/-- The two ends of a side lie on one arc. -/
theorem endLift_mem_of_side [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (hLU : ∀ t a, layoutUnion (fun b => arcSum x (t, a) b) (L t a) =
      g.tetrahedronPart t S ∩ faceSet a) {s : P.Side} {b : Bool} {c : Fin 4} {n : ℕ}
    (hψi : n < arcSum x (tet s.1, face s) c)
    (hψL : endLift φ (s, b) ∈ L (tet s.1) (face s) c n) :
    endLift φ (s, !b) ∈ L (tet s.1) (face s) c n := by
  set a := face s
  set t := tet s.1
  have hcont : ContinuousOn (fun v : ℝ => φ s.1 (rim (P.sides s.1) (s.2 + v))) (Icc 0 1) :=
    (hlift.continuousOn s.1).comp ((continuous_rim _).comp (by fun_prop)).continuousOn
      fun v _ => rim_mem_closedBall _ _
  have hcon := isPreconnected_Icc.image _ hcont
  have hend : ∀ b', endLift φ (s, b') ∈
      (fun v : ℝ => φ s.1 (rim (P.sides s.1) (s.2 + v))) '' Icc 0 1 := fun b' =>
    ⟨turnParam b' 0, turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one), rfl⟩
  have hside : ∀ v ∈ Icc (0 : ℝ) 1, φ s.1 (rim (P.sides s.1) (s.2 + v)) ∈
      g.tetrahedronPart t S ∩ faceSet a := by
    intro v hv
    exact ⟨(hpart _ _).2 ⟨s.1, rfl, hlift.image_eq s.1 ▸
      mem_image_of_mem _ (rim_mem_closedBall _ _)⟩, lift_mem_faceSet hlift s hv⟩
  let others := ⋃ e', ⋃ j ∈ {j | j < arcSum x (t, a) e' ∧ (e', j) ≠ (c, n)},
    L t a e' j
  have hclosed : IsClosed others := isClosed_iUnion_of_finite fun e' =>
    ((Set.finite_Iio (arcSum x (t, a) e')).subset fun j hj => hj.1).isClosed_biUnion
      fun j hj => ((hL t a).isCornerArc e' j hj.1).isClosed
  have hcover : (fun v : ℝ => φ s.1 (rim (P.sides s.1) (s.2 + v))) '' Icc 0 1 ⊆
      L t a c n ∪ others := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨e', j, hj, hej⟩ := mem_layoutUnion.1 ((hLU t a).superset (hside v hv))
    by_cases he : (e', j) = (c, n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl hej
    · exact Or.inr (mem_iUnion.2 ⟨e', mem_biUnion ⟨hj, he⟩ hej⟩)
  by_contra hno
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hcon _ _
    ((hL t a).isCornerArc _ _ hψi).isClosed hclosed hcover ⟨_, hend b, hψL⟩
    ⟨_, hend (!b), (hcover (hend !b)).resolve_left hno⟩
  obtain ⟨e', hz'⟩ := mem_iUnion.1 hz'
  obtain ⟨j, ⟨hj, hne'⟩, hz'⟩ := mem_iUnion₂.1 hz'
  exact Set.disjoint_left.1 ((hL t a).disjoint e' j hj _ _ hψi hne') hz' hz

include hL in
/-- A flag has an end at its point. -/
theorem exists_end_of_flag [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (hLU : ∀ t a, layoutUnion (fun b => arcSum x (t, a) b) (L t a) =
      g.tetrahedronPart t S ∩ faceSet a) (ψ : CellFlag x) :
    ∃ e : P.Side × Bool, ψ.tetrahedron = tet e.1.1 ∧ ψ.face = face e.1 ∧
      IsFlagPoint L ψ (endLift φ e) := by
  obtain ⟨h1, h2, h3⟩ := fourthCorner_ne _ _ _ ψ.face_ne_corner ψ.face_ne_far ψ.corner_ne_far
  obtain ⟨u, hu, -⟩ := ((hL ψ.tetrahedron ψ.face).isCornerArc ψ.corner ψ.index
    ψ.index_lt).existsUnique_end ψ.face_ne_far.symm ψ.corner_ne_far.symm
  obtain ⟨i, hit, hiu⟩ := (hpart _ u).1
    ((hLU _ _).subset (mem_layoutUnion.2 ⟨_, _, ψ.index_lt, hu.1⟩)).1
  rw [← hlift.image_eq] at hiu
  obtain ⟨z, hz, rfl⟩ := hiu
  have ha : (φ i z : Fin 4 → ℝ) ψ.face = 0 := hu.2 _ ψ.face_ne_corner ψ.face_ne_far
  have hd : (φ i z : Fin 4 → ℝ) (fourthCorner ψ.face ψ.corner ψ.far) = 0 := hu.2 _ h2 h3
  have hn : P.sides i ≠ 0 := by have := P.two_le i; omega
  have hz1 : ‖z‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => ?_)
    exact hlift.interior i z (mem_ball_zero_iff.2 hlt) _ ha
  obtain ⟨T, hT, rfl⟩ := exists_rim_eq hn hz1
  obtain ⟨l, v, hv, rfl⟩ : ∃ (l : Fin (P.sides i)) (v : ℝ), v ∈ Ico (0 : ℝ) 1 ∧
      (l : ℝ) + v = T :=
    ⟨⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2⟩, T - ⌊T⌋₊,
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩, by simp⟩
  have hv0 : v = 0 := by
    refine hv.1.eq_of_not_lt' fun hlt => ?_
    exact h1 (((hlift.side ⟨i, l⟩ v ⟨hlt, hv.2⟩ _).1 hd).trans
      ((hlift.side ⟨i, l⟩ v ⟨hlt, hv.2⟩ _).1 ha).symm)
  subst hv0
  have hpt : endLift φ ((⟨i, l⟩, false) : P.Side × Bool) = φ i (rim (P.sides i) (l + 0)) := by
    simp [endLift, endCentre, turnParam]
  rcases (endLift_eq_zero_iff hlift _ _).1 (hpt ▸ ha) with hf | hf
  · exact ⟨(⟨i, l⟩, false), hit.symm, hf, hpt ▸ hu⟩
  · refine ⟨cornerSwap P (⟨i, l⟩, false), ?_, hf, ?_⟩
    · rw [fst_cornerSwap]
      exact hit.symm
    · simp only [endLift, endCentre_cornerSwap, fst_cornerSwap]
      simpa [endLift] using hpt ▸ hu

include hL in
/-- One end is at one flag. -/
theorem injective_flagMap [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    {w : P.Side × Bool → CellFlag x} (hwt : ∀ e, (w e).tetrahedron = tet e.1.1)
    (hwf : ∀ e, (w e).face = face e.1) (hwp : ∀ e, IsFlagPoint L (w e) (endLift φ e)) :
    Function.Injective w := by
  intro e e' hee
  have ht : tet e'.1.1 = tet e.1.1 := by rw [← hwt, ← hwt, hee]
  have hf : face e'.1 = face e.1 := by rw [← hwf, ← hwf, hee]
  have hu' : IsFlagPoint L (w e) (endLift φ e') := hee ▸ hwp e'
  have hpt : endLift φ e' = endLift φ e := by
    obtain ⟨u, -, huu⟩ := ((hL (w e).tetrahedron (w e).face).isCornerArc (w e).corner
      (w e).index (w e).index_lt).existsUnique_end (w e).face_ne_far.symm
      (w e).corner_ne_far.symm
    exact (huu _ hu').trans (huu _ (hwp e)).symm
  have hi : e'.1.1 = e.1.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj _ _ (Ne.symm hne) ht.symm)
      (hlift.image_eq e.1.1 ▸ mem_image_of_mem _ (endCentre_mem_closedBall e))
      (hlift.image_eq e'.1.1 ▸ ⟨_, endCentre_mem_closedBall e', hpt⟩)
  have hce : endCentre P e' = endCentre P e := by
    refine hlift.injOn e.1.1 (endCentre_mem_closedBall e') (endCentre_mem_closedBall e) ?_
    simp only [endLift, hi] at hpt
    exact hpt
  rcases eq_or_eq_cornerSwap hi hce with rfl | rfl
  · rfl
  · exact absurd hf (face_cornerSwap_ne hlift e)

include hL in
/-- The other end of a side is at the flag with the other end of the arc. -/
theorem isFlagPoint_endFlip [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (hLU : ∀ t a, layoutUnion (fun b => arcSum x (t, a) b) (L t a) =
      g.tetrahedronPart t S ∩ faceSet a) {w : P.Side × Bool → CellFlag x}
    (hinj : Function.Injective w) (hwt : ∀ e, (w e).tetrahedron = tet e.1.1)
    (hwf : ∀ e, (w e).face = face e.1) (hwp : ∀ e, IsFlagPoint L (w e) (endLift φ e))
    (e : P.Side × Bool) : IsFlagPoint L (w e).endFlip (endLift φ (e.1, !e.2)) := by
  obtain ⟨s, b⟩ := e
  set ψ := w (s, b) with hψ
  obtain ⟨hψt, hψf⟩ : ψ.tetrahedron = tet s.1 ∧ ψ.face = face s := ⟨hwt _, hwf _⟩
  set a := face s
  set t := tet s.1
  have hψL : endLift φ (s, b) ∈ L t a ψ.corner ψ.index := by
    have := (hwp (s, b)).1
    rwa [← hψ, hψt, hψf] at this
  have hψi : ψ.index < arcSum x (t, a) ψ.corner := by
    have := ψ.index_lt
    rwa [hψt, hψf] at this
  have hsame := endLift_mem_of_side hL hlift hpart hLU hψi hψL
  set ψ' := w (s, !b) with hψ'
  have hψ't : ψ'.tetrahedron = t := hwt _
  have hψ'f : ψ'.face = a := hwf _
  have hψ'L := (hwp (s, !b)).1
  have hψ'i := ψ'.index_lt
  rw [← hψ', hψ't, hψ'f] at hψ'L
  rw [hψ't, hψ'f] at hψ'i
  obtain ⟨hcorner, hindex⟩ := eq_of_mem_layout hL hψi hψ'i hsame hψ'L
  have hfar : ψ'.far ≠ ψ.far := by
    intro e'
    have hψeq : ψ' = ψ := CellFlag.ext (hψ't.trans hψt.symm) (hψ'f.trans hψf.symm) hcorner e'
      hindex
    have := congrArg Prod.snd (hinj hψeq)
    cases b <;> simp at this
  have hfe : ψ'.far = fourthCorner ψ.face ψ.corner ψ.far :=
    eq_fourthCorner _ _ _ _ ψ.face_ne_corner ψ.face_ne_far ψ.corner_ne_far
      (hψf ▸ hψ'f ▸ ψ'.face_ne_far.symm) (hcorner ▸ ψ'.corner_ne_far.symm) hfar
  show IsFlagPoint L ψ.endFlip _
  refine ⟨?_, ?_⟩
  · show _ ∈ L ψ.tetrahedron ψ.face ψ.corner ψ.index
    rwa [hψt, hψf]
  · show _ ∈ edgeOf ψ.corner (fourthCorner ψ.face ψ.corner ψ.far)
    rw [← hfe, ← hcorner]
    exact (hwp (s, !b)).2

end Points

/-- **The ends are the flags of the cells**, with their three involutions. -/
theorem exists_endFlagEquiv [Finite τ] [Fintype ι] (hlift : PresentationLift P tet D φ face)
    (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (h : g.HasPieceCoordinates S x) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    ∃ ω : P.Side × Bool ≃ CellFlag x,
      (∀ e, (ω e).tetrahedron = tet e.1.1 ∧ (ω e).face = face e.1) ∧
      (∀ e : P.Side × Bool, ω (e.1, !e.2) = endPerm x (ω e)) ∧
      (∀ e, ω (cornerSwap P e) = sidePerm x (ω e)) ∧
      ∀ e, ω (glueEnd P univ e) = g.sheetPerm hx (ω e) := by
  classical
  have := Fintype.ofFinite τ
  have hc := h.isCompatible g hoct
  have hnum : ∀ t a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
      layoutUnion (fun b => arcSum x (t, a) b) L = g.tetrahedronPart t S ∩ faceSet a := by
    intro t a
    obtain ⟨D₀, hD₀, hd₀, hpart₀⟩ := h t
    have hD' := exists_layered_numbering hc t (hoct t) D₀ hD₀ hd₀
    obtain ⟨D', -, -, -, hlay⟩ := hD'
    obtain ⟨L, hL, hLU, -⟩ := hlay a
    exact ⟨L, hL, by rw [hLU, hpart₀]⟩
  choose L hL hLU using hnum
  -- the other zero of the point of an end in the face of its flag
  have hfourth : ∀ (e : P.Side × Bool) (ψ : CellFlag x), ψ.face = face e.1 →
      IsFlagPoint L ψ (endLift φ e) →
      face (cornerSwap P e).1 = fourthCorner ψ.face ψ.corner ψ.far := by
    intro e ψ hf hu
    obtain ⟨h1, h2, h3⟩ :=
      fourthCorner_ne _ _ _ ψ.face_ne_corner ψ.face_ne_far ψ.corner_ne_far
    exact (((endLift_eq_zero_iff hlift e _).1 (hu.2 _ h2 h3)).resolve_left
      fun e' => h1 (e'.trans hf.symm)).symm
  -- one flag at one end
  have huniq : ∀ (e : P.Side × Bool) (ψ ψ' : CellFlag x), ψ.tetrahedron = tet e.1.1 →
      ψ'.tetrahedron = tet e.1.1 → ψ.face = face e.1 → ψ'.face = face e.1 →
      IsFlagPoint L ψ (endLift φ e) → IsFlagPoint L ψ' (endLift φ e) → ψ = ψ' := by
    intro e ψ ψ' ht ht' hf hf' hu hu'
    have e1 := hfourth e ψ hf hu
    have e2 := hfourth e ψ' hf' hu'
    obtain ⟨t, a, b, c, i, hab, hac, hbc, hi⟩ := ψ
    obtain ⟨t', a', b', c', i', hab', hac', hbc', hi'⟩ := ψ'
    dsimp only [IsFlagPoint] at ht ht' hf hf' hu hu' e1 e2
    subst ht ht' hf hf'
    obtain ⟨rfl, rfl⟩ := eq_of_mem_layout hL hi hi' hu.1 hu'.1
    refine CellFlag.ext rfl rfl rfl ?_ rfl
    show c = c'
    rw [← (fourthCorner_fourthCorner (face e.1) b' c).1, ← e1, e2]
    exact (fourthCorner_fourthCorner (face e.1) b' c').1
  choose w hwt hwf hwp using exists_isFlagPoint hL hlift hpart hLU
  have hkey : ∀ (e : P.Side × Bool) (ψ : CellFlag x), ψ.tetrahedron = tet e.1.1 →
      ψ.face = face e.1 → IsFlagPoint L ψ (endLift φ e) → w e = ψ := fun e ψ ht hf hu =>
    huniq e _ ψ (hwt e) ht (hwf e) hf (hwp e) hu
  have hinj : Function.Injective w := injective_flagMap hL hlift hdisj hwt hwf hwp
  have hsurj : Function.Surjective w := fun ψ =>
    let ⟨e, h1, h2, h3⟩ := exists_end_of_flag hL hlift hpart hLU ψ
    ⟨e, hkey e ψ h1 h2 h3⟩
  refine ⟨Equiv.ofBijective w ⟨hinj, hsurj⟩, fun e => ⟨hwt e, hwf e⟩, fun e => ?_, fun e => ?_,
    fun e => ?_⟩
  · -- the other end of a side
    exact hkey (e.1, !e.2) (w e).endFlip (hwt e) (hwf e) (isFlagPoint_endFlip hL hlift hpart hLU
      hinj hwt hwf hwp e)
  · -- the other side at a corner
    set ψ := w e with hψ
    have hd := hfourth e ψ (hwf e) (hwp e)
    have hpt : endLift φ (cornerSwap P e) = endLift φ e := by
      simp only [endLift, endCentre_cornerSwap, fst_cornerSwap]
    set ψ' := w (cornerSwap P e) with hψ'
    refine eq_sideFlip_of_isFlagPoint hL hLU (hwp e) (hpt ▸ hwp (cornerSwap P e)) ?_ ?_ ?_
    · exact (hwt _).trans ((congrArg tet (fst_cornerSwap e)).trans (hwt e).symm)
    · exact (hwf _).trans hd
    · have hd' := hfourth (cornerSwap P e) ψ' (hwf _) (hwp _)
      rw [cornerSwap_cornerSwap, ← hwf e, hψ', hwf (cornerSwap P e), hd] at hd'
      have key : ∀ a b c b' c' : Fin 4, a ≠ b → a ≠ c → b ≠ c → fourthCorner a b c ≠ b' →
          fourthCorner a b c ≠ c' → b' ≠ c' → a = fourthCorner (fourthCorner a b c) b' c' →
          (b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b) := by decide +kernel
      have hf' : ψ'.face = fourthCorner ψ.face ψ.corner ψ.far := (hwf _).trans hd
      exact key _ _ _ _ _ ψ.face_ne_corner ψ.face_ne_far ψ.corner_ne_far
        (fun e' => ψ'.face_ne_corner (hf'.trans e'))
        (fun e' => ψ'.face_ne_far (hf'.trans e')) ψ'.corner_ne_far hd'
  · -- the glued end
    set ψ := w e with hψ
    have hpf := hlift.partner_face e.1
    refine hkey _ (g.sheetFlip hx ψ) ?_ ?_ ?_
    · show (g.partner (ψ.tetrahedron, ψ.face)).1 = _
      rw [hψ, hwt, hwf, ← hpf, glueEnd_of_mem (mem_univ _)]
    · show (g.partner (ψ.tetrahedron, ψ.face)).2 = _
      rw [hψ, hwt, hwf, ← hpf, glueEnd_of_mem (mem_univ _)]
    · obtain ⟨hin, hedge⟩ := hwp e
      rw [endLift_glueEnd hlift, ← hwt e, ← hwf e]
      refine ⟨h.mem_glued_layout (hL _ _) (hLU _ _) (hL _ _) (hLU _ _) ψ.index_lt hin,
        fun j hj hj' => ?_⟩
      obtain ⟨j, rfl⟩ := (g.vertexMap (ψ.tetrahedron, ψ.face)).surjective j
      simpa [← hψ] using hedge j (fun e' => hj (e' ▸ rfl)) fun e' => hj' (e' ▸ rfl)

end NormalSurfaces.Haken

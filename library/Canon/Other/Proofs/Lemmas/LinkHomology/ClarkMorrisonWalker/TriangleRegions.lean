import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SeamRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleLevels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TrianglePair

/-!
# The curves and regions of a surface between states of two triangles

Off the triangles the surface is a cylinder on the strands of the first diagram. So its Euler
characteristic is the count at the triangle, for the pairing of the ways out by those strands,
and a number that depends on the first diagram and state alone.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.four_mul_eulerChar`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- The point is a seam outside the triangle. -/
def IsStopPoint (D : LinkDiagram) (B : Finset (Fin D.numCrossings))
    (v : Fin 3 ↪ Fin D.numCrossings) (P : MarkedPoint D.toUnorientedDiagram) : Prop :=
  ∃ z, P = inl z ∧ IsOuterMark D B v z.1

/-- The point is on no side of the triangle, unless all points are allowed. -/
def IsJoinedPoint (all : Bool) (F : Frame) (v : Fin 3 ↪ Fin D.numCrossings)
    (base : Fin 3 → Fin 4) (P : MarkedPoint D.toUnorientedDiagram) : Prop :=
  all = true ∨ ∀ x, ¬IsOut x → P ≠ inl (cornerSlot F.clockwise v base x)

theorem IsStopPoint.isJoinedPoint {P : MarkedPoint D.toUnorientedDiagram}
    (h : IsStopPoint D B v P) (all : Bool) : IsJoinedPoint all F v base P := by
  obtain ⟨z, rfl, hz, -⟩ := h
  exact .inr fun x _ h => hz x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm

/-- A side of a triangle is a strand of its own. -/
theorem IsFramedEnd.eq_of_cutSetoid_side (hE : IsFramedEnd D B F π false v base) {x : Slot}
    (hx : ¬IsOut x) {P : MarkedPoint D.toUnorientedDiagram}
    (h : cutSetoid D (IsCutCrossing D B v) (inl (cornerSlot F.clockwise v base x)) P) :
    P = inl (cornerSlot F.clockwise v base x) ∨
      P = inl (cornerSlot F.clockwise v base (side x)) := by
  set slot := cornerSlot F.clockwise v base
  let S : MarkedPoint D.toUnorientedDiagram → Prop := fun P =>
    P = inl (slot x) ∨ P = inl (slot (side x))
  have hedge : ∀ z, S (inl z) → S (inl (D.edge z)) := by
    rintro z (h | h) <;> obtain rfl := Sum.inl.inj h
    · exact .inr (congrArg inl (hE.edge_eq x hx))
    · exact .inl (congrArg inl ((congrArg D.edge (hE.edge_eq x hx).symm).trans (D.edge_edge _)))
  have hle : cutSetoid D (IsCutCrossing D B v) ≤ Setoid.ker S :=
    cutSetoid_le_iff.2 ⟨fun z => propext ⟨hedge z, fun h => D.edge_edge z ▸ hedge _ h⟩,
      fun z hz => propext ⟨fun h => absurd (Or.inl ?_) hz, fun h => absurd (Or.inl ?_) hz⟩⟩
  · exact Eq.mp (show S (inl (slot x)) = S P from hle h) (Or.inl rfl)
  all_goals
    rcases h with h | h <;> obtain h' := congrArg Prod.fst (Sum.inl.inj h)
  · exact ⟨_, h'.symm⟩
  · exact ⟨_, h'.symm⟩
  · exact ⟨_, ((orientedPartner_fst z).symm.trans h').symm⟩
  · exact ⟨_, ((orientedPartner_fst z).symm.trans h').symm⟩

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)

/-- Two copies of the points of the first diagram as the points of both. -/
def pointEquiv (_hP : IsFramedPair D D' B B' F π v base v' base' e G)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) :
    Bool × MarkedPoint D.toUnorientedDiagram ≃ EndPoint D D' :=
  (Equiv.boolProdEquivSum _).trans (Equiv.sumCongr (Equiv.refl _) (G.sumCongr φ))

include hP

@[simp]
theorem pointEquiv_false (P : MarkedPoint D.toUnorientedDiagram) :
    hP.pointEquiv φ (false, P) = inl P := rfl

@[simp]
theorem pointEquiv_true (P : MarkedPoint D.toUnorientedDiagram) :
    hP.pointEquiv φ (true, P) = inr (Sum.map G φ P) := rfl

/-- The point of a place. -/
theorem pointEquiv_levelPoint (x : Place) :
    hP.pointEquiv φ (levelPoint F π v base x) = Sum.map inl inl (hP.placeSlot x) := by
  obtain ⟨_ | _, x⟩ := x
  · rfl
  · simp only [levelPoint, pointEquiv_true, Sum.map_inl, hP.map_corner, placeSlot, Sum.map_inr]
    rw [show π.across (π.acrossAt true x) = x from π.acrossAt_acrossAt true x]

theorem orientedPartner_map {c : Fin D.numCrossings} (hc : ∀ k, v k ≠ c) (r : Fin 4) :
    orientedPartner D' (G (c, r)) = G (orientedPartner D (c, r)) := by
  rw [hP.map_outer c r hc, show orientedPartner D (c, r) = (c, (orientedPartner D (c, r)).2) from
    Prod.ext (orientedPartner_fst (c, r)) rfl, hP.map_outer _ _ hc]
  simp [orientedPartner, UnorientedDiagram.smoothPartner, hP.isPositive_eq c hc]

theorem not_isDisorientedAt_map {c : Fin D.numCrossings} {r : Fin 4}
    (hc : ¬IsCutCrossing D B v c) : ¬IsDisorientedAt D' B' (G (c, r)).1 := by
  have hv : ∀ k, v k ≠ c := fun k h => hc (.inl ⟨k, h⟩)
  rw [hP.map_outer c r hv]
  exact fun h => hc (.inr ((hP.isDisorientedAt_iff c hv).1 h))

variable {μ : Mark → Mark} (hμ : F.IsMarkPairing π μ)

/-- The point of a side of a mark at a corner. -/
theorem sidePoint_liftedMark (m : {m : Mark // F.IsMark π m}) (b : Bool) :
    sidePoint (hP.liftedMark m, b) = Sum.map inl inl (hP.placeSlot (F.markSide π m.1 b)) := by
  rw [← hP.map_markSlot_liftedMark m b]
  rcases hP.liftedMark m with n | n <;> rfl

/-- Each arc and each side of a corner runs along a curve. -/
theorem curvePoints_arc (x : Place) :
    curvePoints B B' (hP.liftMate hμ) (Sum.map inl inl (hP.placeSlot x))
        (Sum.map inl inl (hP.placeSlot (F.arc π μ x))) ∧
      curvePoints B B' (hP.liftMate hμ) (Sum.map inl inl (hP.placeSlot x))
        (Sum.map inl inl (hP.placeSlot (x.1, side x.2))) := by
  constructor
  · unfold Frame.arc
    split_ifs with hd
    · rcases hs : F.sideMark π x with _ | ⟨m, b⟩
      · exact Setoid.refl' _ _
      · have hx : F.markSide π m b = x := by simpa using List.find?_some hs
        subst hx
        have hm : F.IsMark π m := hd
        have := curvePoints_mate (hP.isSeamPairing_liftMate hμ) (hP.liftedMark ⟨m, hm⟩, b)
        rw [hP.liftMate_liftedMark, hP.sidePoint_liftedMark, hP.sidePoint_liftedMark] at this
        exact this
    · obtain ⟨_ | _, x⟩ := x
      · have h' : ¬IsDisorientedAt D B (cornerSlot F.clockwise v base x).1 := fun h =>
          hd ((hP.lower.isDisorientedAt_iff _).1 h)
        refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        have : orientedPartner D (cornerSlot F.clockwise v base x) =
            cornerSlot F.clockwise v base (partner (π.state false) x) := by
          rw [← hP.lower.smoothPartner_eq, ← markStop_eq_orientedPartner h', markStop, if_neg h']
        exact this ▸ cutSetoid_orientedPartner h'
      · have h' : ¬IsDisorientedAt D' B' (cornerSlot F.clockwise v' base' x).1 := fun h =>
          hd ((hP.upper.isDisorientedAt_iff _).1 h)
        refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        have : orientedPartner D' (cornerSlot F.clockwise v' base' x) =
            cornerSlot F.clockwise v' base' (partner (π.state true) x) := by
          rw [← hP.upper.smoothPartner_eq, ← markStop_eq_orientedPartner h', markStop, if_neg h']
        exact this ▸ cutSetoid_orientedPartner h'
  · obtain ⟨l, x⟩ := x
    by_cases hx : IsOut x
    · rw [show side x = x from (by decide : ∀ x : Slot, IsOut x → side x = x) x hx]
    · cases l
      · refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        exact hP.lower.edge_eq x hx ▸ cutSetoid_edge _
      · refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        exact hP.upper.edge_eq x hx ▸ cutSetoid_edge _

/-- Pairs of places as pairs of points. -/
abbrev pairsAt (_hP : IsFramedPair D D' B B' F π v base v' base' e G)
    (ps : List (Fin 24 × Fin 24)) : Setoid (Bool × MarkedPoint D.toUnorientedDiagram) :=
  EqvGen.setoid (Relation.Map (fun x x' => (Pair.index x, Pair.index x') ∈ ps)
    (levelPoint F π v base) (levelPoint F π v base))

omit hP in
theorem mem_curvePairs {x x' : Place}
    (h : (Pair.index x, Pair.index x') ∈ F.curvePairs π μ) :
    x' = F.arc π μ x ∨ x' = (x.1, side x.2) := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨z, -, hz⟩ := List.mem_map.1 h <;>
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz <;> obtain rfl := index_injective h₁
  exacts [.inl (index_injective h₂).symm, .inr (index_injective h₂).symm]

/-- The curves are the outer strands, joined at outer seams, and the pairs at the corners. -/
theorem comap_curvePoints :
    (curvePoints B B' (hP.liftMate hμ)).comap (hP.pointEquiv φ) =
      twoLevels (cutSetoid D (IsCutCrossing D B v)) (IsStopPoint D B v) ⊔
        hP.pairsAt (F.curvePairs π μ) := by
  set T := twoLevels (cutSetoid D (IsCutCrossing D B v)) (IsStopPoint D B v) ⊔
    hP.pairsAt (F.curvePairs π μ) with hT
  have hmate := hP.isSeamPairing_liftMate hμ
  refine le_antisymm ?_ (sup_le (twoLevels_le ?_ ?_) (Setoid.eqvGen_le ?_))
  · have hlev : ∀ l {P Q}, cutSetoid D (IsCutCrossing D B v) P Q → T (l, P) (l, Q) := fun l P Q h =>
      le_sup_left (b := hP.pairsAt (F.curvePairs π μ)) ⟨h, .inl rfl⟩
    have hpair : ∀ x, T (levelPoint F π v base x) (levelPoint F π v base (F.arc π μ x)) :=
      fun x => le_sup_right (a := twoLevels _ _) (.rel _ _ ⟨x, _, List.mem_append_left _
        (List.mem_map_of_mem (mem_allPlaces x)), rfl, rfl⟩)
    have hplace : ∀ x, (hP.pointEquiv φ).symm (Sum.map inl inl (hP.placeSlot x)) =
        levelPoint F π v base x := fun x => by
      rw [Equiv.symm_apply_eq, hP.pointEquiv_levelPoint φ]
    have hcorner : ∀ x : Place, ¬F.IsDisoriented π x.1 x.2.1 →
        T (levelPoint F π v base x) (levelPoint F π v base (x.1, partner (π.state x.1) x.2)) :=
      fun x hx => by
        have := hpair x
        rwa [Frame.arc, if_neg hx] at this
    have hup : ∀ z, (hP.pointEquiv φ).symm (inr (inl (G z))) = (true, inl z) := fun z =>
      (hP.pointEquiv φ).symm_apply_eq.2 rfl
    suffices H : curvePoints B B' (hP.liftMate hμ) ≤ T.comap (hP.pointEquiv φ).symm by
      intro w w' h
      have := H h
      rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact this
    have hlow : cutSetoid D (IsDisorientedAt D B) ≤
        T.comap fun P => (hP.pointEquiv φ).symm (inl P) := by
      refine cutSetoid_le_iff.2 ⟨fun z => hlev false (cutSetoid_edge z), fun z hz => ?_⟩
      by_cases hc : ∃ k, v k = z.1
      · obtain ⟨k, hk⟩ := hc
        obtain ⟨x, rfl⟩ := exists_cornerSlot_eq F.clockwise v base hk
        have := hcorner (false, x) fun h => hz ((hP.lower.isDisorientedAt_iff _).2 h)
        simp only [Setoid.comap_rel]
        rw [← markStop_eq_orientedPartner hz, markStop, if_neg hz, hP.lower.smoothPartner_eq]
        exact this
      · exact hlev false (cutSetoid_orientedPartner (not_or.2 ⟨hc, hz⟩))
    have hupp : cutSetoid D' (IsDisorientedAt D' B') ≤
        T.comap fun P => (hP.pointEquiv φ).symm (inr P) := by
      refine cutSetoid_le_iff.2 ⟨fun z => ?_, fun z hz => ?_⟩
      · obtain ⟨z, rfl⟩ := G.surjective z
        rw [← hP.map_edge z]
        simp only [Setoid.comap_rel, hup]
        exact hlev true (cutSetoid_edge z)
      · obtain ⟨⟨c, r⟩, rfl⟩ := G.surjective z
        by_cases hc : ∃ k, v k = c
        · obtain ⟨k, hk⟩ := hc
          obtain ⟨x, hx⟩ := exists_cornerSlot_eq F.clockwise v base (z := (c, r)) hk
          rw [← hx, hP.map_corner] at hz ⊢
          have := hcorner (true, π.across x) fun h => hz ((hP.upper.isDisorientedAt_iff _).2 h)
          simp only [Setoid.comap_rel]
          rw [← markStop_eq_orientedPartner hz, markStop, if_neg hz, hP.upper.smoothPartner_eq]
          convert this using 1 <;> exact hplace (true, _)
        · have hnd : ¬IsDisorientedAt D B c := fun h => hz (by
            rw [hP.map_outer c r (not_exists.1 hc)]
            exact (hP.isDisorientedAt_iff c (not_exists.1 hc)).2 h)
          rw [hP.orientedPartner_map (not_exists.1 hc)]
          simp only [Setoid.comap_rel, hup]
          exact hlev true (cutSetoid_orientedPartner (not_or.2 ⟨hc, hnd⟩))
    have hacross : ∀ P a a', IsStopPoint D B v P → a = (false, P) → a' = (true, P) → T a a' :=
      fun P a a' hS ha ha' => by
        subst ha ha'
        exact le_sup_left (b := hP.pairsAt (F.curvePairs π μ))
          ⟨Setoid.refl' _ P, .inr ⟨P, Setoid.refl' _ P, hS⟩⟩
    have hseam : ∀ x, T ((hP.pointEquiv φ).symm (sidePoint x))
        ((hP.pointEquiv φ).symm (sidePoint (hP.liftMate hμ x.1, x.2))) := by
      rintro ⟨z, b⟩
      rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
      · rw [hP.liftMate_liftedMark, hP.sidePoint_liftedMark, hP.sidePoint_liftedMark, hplace,
          hplace]
        have := hpair (F.markSide π m.1 b)
        rwa [Frame.arc, if_pos, Frame.sideMark_markSide] at this
        exact m.2
      · rw [hP.liftMate_inl hμ hm]
        refine hacross _ _ _ ⟨markSlot D B m b, rfl, hm, m.1.2⟩ rfl ?_
        refine (hP.pointEquiv φ).symm_apply_eq.2 ?_
        refine congrArg (fun z => inr (inl z)) ?_
        refine Eq.trans ?_ (hP.map_outer m.1.1 _ hm).symm
        simp [markSlot, hP.isPositive_eq _ hm]
      · have hm' := hP.forall_ne_symm hm
        rw [hP.liftMate_inr hμ hm]
        set n : StateMark D B := (⟨e.symm m.1.1, (hP.isDisorientedAt_iff _ hm').1
          (by simpa using m.1.2)⟩, m.2)
        refine T.symm' (hacross _ _ _ ⟨markSlot D B n b, rfl, hm', n.1.2⟩ rfl ?_)
        refine (hP.pointEquiv φ).symm_apply_eq.2 ?_
        refine congrArg (fun z => inr (inl z)) ?_
        refine Eq.trans ?_ (hP.map_outer n.1.1 _ hm').symm
        have := hP.isPositive_eq _ hm'
        rw [Equiv.apply_symm_apply] at this
        simp [markSlot, n, this]
    refine Setoid.eqvGen_le ?_
    intro z z' hzz
    rcases z with P | P <;> rcases z' with P' | P'
    · rcases hzz with hP' | ⟨m, m', b, hm, rfl, rfl⟩
      · exact hlow hP'
      · exact T.trans' (hseam (inl m, b))
          (Quotient.exact (congrArg (fun k => Quotient.mk T ((hP.pointEquiv φ).symm
            (sidePoint (k, b)))) hm))
    · obtain ⟨m, m', b, hm, rfl, rfl⟩ := hzz
      exact T.trans' (hseam (inl m, b))
        (Quotient.exact (congrArg (fun k => Quotient.mk T ((hP.pointEquiv φ).symm
          (sidePoint (k, b)))) hm))
    · exact hzz.elim
    · rcases hzz with hP' | ⟨m, m', b, hm, rfl, rfl⟩
      · exact hupp hP'
      · exact T.trans' (hseam (inr m, b))
          (Quotient.exact (congrArg (fun k => Quotient.mk T ((hP.pointEquiv φ).symm
            (sidePoint (k, b)))) hm))
  · intro l P Q hPQ
    refine cutSetoid_le_iff (s := Setoid.comap (fun P => hP.pointEquiv φ (l, P))
      (curvePoints B B' (hP.liftMate hμ))) |>.2 ⟨fun z => ?_, fun z hz => ?_⟩ hPQ
    · cases l
      · exact .rel _ _ (show CurveLink B B' _ _ _ from .inl (cutSetoid_edge z))
      · refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        show cutSetoid D' _ (inl (G z)) (inl (G (D.edge z)))
        rw [hP.map_edge]
        exact cutSetoid_edge _
    · obtain ⟨c, r⟩ := z
      have hv : ∀ k, v k ≠ c := fun k h => hz (.inl ⟨k, h⟩)
      cases l
      · exact .rel _ _ (show CurveLink B B' _ _ _ from
          .inl (cutSetoid_orientedPartner fun h => hz (.inr h)))
      · refine .rel _ _ (show CurveLink B B' _ _ _ from .inl ?_)
        show cutSetoid D' _ (inl (G (c, r))) (inl (G (orientedPartner D (c, r))))
        rw [← hP.orientedPartner_map hv r]
        exact cutSetoid_orientedPartner (hP.not_isDisorientedAt_map hz)
  · rintro _ ⟨z, rfl, hv, hd⟩
    obtain ⟨⟨m, b⟩, rfl⟩ := exists_markSlot hd
    have hm : ∀ k, v k ≠ m.1.1 := hv
    have := Setoid.trans' _ (curvePoints_mate hmate (inl m, b))
      (Quotient.exact (congrArg (fun k => Quotient.mk (curvePoints B B' (hP.liftMate hμ))
        (sidePoint (k, b))) (hP.liftMate_inl hμ hm)))
    show curvePoints B B' _ (inl (inl (markSlot D B m b))) (inr (inl (G (markSlot D B m b))))
    rw [show G (markSlot D B m b) =
      markSlot D' B' (⟨e m.1.1, (hP.isDisorientedAt_iff _ hm).2 m.1.2⟩, m.2) b from
      (hP.map_outer m.1.1 _ hm).trans (by simp [markSlot, hP.isPositive_eq _ hm])]
    exact this
  · rintro _ _ ⟨x, x', hx, rfl, rfl⟩
    show curvePoints B B' _ (hP.pointEquiv φ _) (hP.pointEquiv φ _)
    rw [hP.pointEquiv_levelPoint, hP.pointEquiv_levelPoint]
    rcases mem_curvePairs hx with rfl | rfl
    exacts [(hP.curvePoints_arc hμ x).1, (hP.curvePoints_arc hμ x).2]

omit hP in
/-- An outer slot at a corner is a joined point. -/
theorem isJoinedPoint_of_isOut {y : Slot} (hy : IsOut y) :
    IsJoinedPoint false F v base (inl (cornerSlot F.clockwise v base y)) :=
  .inr fun _ hx h => hx (cornerSlot_injective (Sum.inl.inj h) ▸ hy)

/-- The points that the links join. -/
def joinedPoints (_hP : IsFramedPair D D' B B' F π v base v' base' e G)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (all : Bool) (z z' : EndPoint D D') :
    Prop :=
  ∃ P, IsJoinedPoint all F v base P ∧ z = inl P ∧ z' = inr (Sum.map G φ P)

/-- With the links, the regions. -/
theorem comap_regions (all : Bool) :
    (curvePoints B B' (hP.liftMate hμ) ⊔ EqvGen.setoid (hP.joinedPoints φ all)).comap
        (hP.pointEquiv φ) =
      twoLevels (cutSetoid D (IsCutCrossing D B v)) (IsJoinedPoint false F v base) ⊔
        hP.pairsAt (F.curvePairs π μ ++ π.joinPairs all) := by
  have hcurve := hP.comap_curvePoints φ hμ
  set C := curvePoints B B' (hP.liftMate hμ)
  set J := EqvGen.setoid (hP.joinedPoints φ all)
  set T := twoLevels (cutSetoid D (IsCutCrossing D B v)) (IsJoinedPoint false F v base) ⊔
    hP.pairsAt (F.curvePairs π μ ++ π.joinPairs all)
  have hle : C.comap (hP.pointEquiv φ) ≤ T := by
    rw [hcurve]
    refine sup_le ?_ ?_
    · rintro u w ⟨h₁, h₂⟩
      exact le_sup_left (b := hP.pairsAt _)
        ⟨h₁, h₂.imp_right fun ⟨z, hz, hS⟩ => ⟨z, hz, hS.isJoinedPoint false⟩⟩
    · refine Setoid.eqvGen_le fun u w ⟨x, x', h, hu, hw⟩ =>
        le_sup_right (a := twoLevels _ _)
          (.rel _ _ ⟨x, x', List.mem_append_left _ h, hu, hw⟩)
  refine le_antisymm ?_ (sup_le (twoLevels_le ?_ ?_) (Setoid.eqvGen_le ?_))
  · suffices H : C ⊔ J ≤ T.comap (hP.pointEquiv φ).symm by
      intro w w' h
      have := H h
      rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact this
    refine sup_le (fun z z' h => hle ?_) (Setoid.eqvGen_le ?_)
    · show C (hP.pointEquiv φ _) (hP.pointEquiv φ _)
      simpa using h
    · rintro _ _ ⟨P, hall, rfl, rfl⟩
      show T ((hP.pointEquiv φ).symm (inl P)) ((hP.pointEquiv φ).symm (inr (Sum.map G φ P)))
      rw [show (hP.pointEquiv φ).symm (inl P) = (false, P) from rfl,
        show (hP.pointEquiv φ).symm (inr (Sum.map G φ P)) = (true, P) from
          (hP.pointEquiv φ).symm_apply_eq.2 rfl]
      by_cases hout : IsJoinedPoint false F v base P
      · exact le_sup_left (b := hP.pairsAt _)
          ⟨Setoid.refl' _ P, .inr ⟨P, Setoid.refl' _ P, hout⟩⟩
      · simp only [IsJoinedPoint, Bool.false_eq_true, false_or, not_forall, not_not] at hout
        obtain ⟨x, hx, rfl⟩ := hout
        refine le_sup_right (a := twoLevels _ _) (.rel _ _
          ⟨(false, x), (true, π.across x), List.mem_append_right _ ?_, rfl, ?_⟩)
        · refine List.mem_map.2 ⟨(false, x), List.mem_filter.2 ⟨mem_allPlaces _, ?_⟩, rfl⟩
          rcases hall with hall | hall
          · simp [hall]
          · exact absurd rfl (hall x hx)
        · exact congrArg (fun z => (true, (inl (cornerSlot F.clockwise v base z) :
            MarkedPoint D.toUnorientedDiagram))) (π.acrossAt_acrossAt true x)
  · intro l x y h
    have h' : C.comap (hP.pointEquiv φ) (l, x) (l, y) := by
      rw [hcurve]
      exact le_sup_left (b := hP.pairsAt _) ⟨h, .inl rfl⟩
    exact le_sup_left (b := J) h'
  · intro P hout
    exact le_sup_right (a := C) (.rel _ _ ⟨P, .inr (hout.resolve_left Bool.false_ne_true),
      rfl, rfl⟩)
  · rintro _ _ ⟨x, x', h, rfl, rfl⟩
    rcases List.mem_append.1 h with h | h
    · have h' : C.comap (hP.pointEquiv φ) (levelPoint F π v base x)
          (levelPoint F π v base x') := by
        rw [hcurve]
        exact le_sup_right (a := twoLevels _ _) (.rel _ _ ⟨x, x', h, rfl, rfl⟩)
      exact le_sup_left (b := J) h'
    · obtain ⟨⟨l, z⟩, hz, hzx⟩ := List.mem_map.1 h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hzx
      obtain rfl := index_injective h₁
      obtain rfl := index_injective h₂
      simp only [List.mem_filter, mem_allPlaces, true_and, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hz
      obtain ⟨rfl, hz⟩ := hz
      refine le_sup_right (a := C) (.rel _ _ ⟨inl (cornerSlot F.clockwise v base z), ?_, rfl, ?_⟩)
      · exact hz.imp_right fun hz y hy h =>
          hy (cornerSlot_injective (Sum.inl.inj h) ▸ hz)
      · simp [levelPoint, show π.acrossAt true (π.across z) = z from π.acrossAt_acrossAt true z]

/-- The crossings that a state resolves in the disoriented way, at and off the corners. -/
theorem card_isDisorientedAt :
    Fintype.card {c // IsDisorientedAt D B c} =
        (Finset.univ.filter fun k => F.IsDisoriented π false k).card +
          (Finset.univ.filter (IsOuterMark D B v)).card ∧
      Fintype.card {c // IsDisorientedAt D' B' c} =
        (Finset.univ.filter fun k => F.IsDisoriented π true k).card +
          (Finset.univ.filter (IsOuterMark D B v)).card := by
  have key : ∀ {n : ℕ} (w : Fin 3 ↪ Fin n) (p : Fin n → Prop) (q : Fin 3 → Prop)
      (s : Finset (Fin n)), (∀ k, p (w k) ↔ q k) → (∀ c, c ∈ s ↔ (∀ k, w k ≠ c) ∧ p c) →
      Fintype.card {c // p c} = (Finset.univ.filter q).card + s.card := by
    intro n w p q s hq hs
    rw [Fintype.card_subtype, ← Finset.card_map w, ← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        hs]
      constructor
      · intro hc
        by_cases h : ∃ k, w k = c
        · obtain ⟨k, rfl⟩ := h
          exact .inl ⟨k, (hq k).1 hc, rfl⟩
        · exact .inr ⟨not_exists.1 h, hc⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨-, hc⟩)
        exacts [(hq k).2 hk, hc]
    · rw [Finset.disjoint_left]
      rintro _ hc hs'
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hc
      exact ((hs _).1 hs').1 k rfl
  have h₀ := key v (IsDisorientedAt D B) _ (Finset.univ.filter (IsOuterMark D B v))
    hP.lower.isDisorientedAt_iff fun c => by simp [IsOuterMark]
  refine ⟨by convert h₀, ?_⟩
  rw [← Finset.card_map e.toEmbedding (s := Finset.univ.filter (IsOuterMark D B v))]
  suffices h₁ : ∀ c, c ∈ (Finset.univ.filter (IsOuterMark D B v)).map e.toEmbedding ↔
      (∀ k, v' k ≠ c) ∧ IsDisorientedAt D' B' c by
    have := key v' (IsDisorientedAt D' B') _ _ hP.upper.isDisorientedAt_iff h₁
    convert this
  intro c
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, IsOuterMark]
  constructor
  · rintro ⟨hv, hd⟩
    have := hP.forall_ne_map hv
    rw [e.apply_symm_apply] at this
    exact ⟨this, by simpa using (hP.isDisorientedAt_iff _ hv).2 hd⟩
  · rintro ⟨hv, hd⟩
    exact ⟨hP.forall_ne_symm hv,
      (hP.isDisorientedAt_iff _ (hP.forall_ne_symm hv)).1 (by simpa using hd)⟩

/-- The Euler characteristic is the count at the triangle and a number of the first state. -/
theorem four_mul_eulerChar {E : Way → Way}
    (hclass : ∀ x x', cutSetoid D (IsCutCrossing D B v) (inl (cornerSlot F.clockwise v base x))
        (inl (cornerSlot F.clockwise v base x')) ↔
      x' = x ∨ (¬IsOut x ∧ x' = side x) ∨ ∃ y, x = F.wayOut y ∧ x' = F.wayOut (E y))
    (hstop : ∀ x, (∃ z, IsOuterMark D B v z.1 ∧
        cutSetoid D (IsCutCrossing D B v) (inl (cornerSlot F.clockwise v base x)) (inl z)) ↔
      ∃ y, x = F.wayOut y ∧ E y = y)
    (all : Bool) {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ all z z') :
    4 * (stateSurface (hP.isSeamPairing_liftMate hμ) join).eulerChar =
      F.bracket π μ all E +
        (8 * (missedClasses D B F v base (IsJoinedPoint false F v base) : ℤ) -
          4 * missedClasses D B F v base (IsStopPoint D B v) -
          8 * (Finset.univ.filter (IsOuterMark D B v)).card) := by
  have hJ : EqvGen.setoid join = EqvGen.setoid (hP.joinedPoints φ all) :=
    congrArg _ (funext fun z => funext fun z' => propext (hjoin z z'))
  have hside : ∀ x : Place,
      (Pair.index x, Pair.index (x.1, side x.2)) ∈ F.curvePairs π μ := fun x =>
    List.mem_append_right _ (List.mem_map_of_mem (mem_allPlaces x))
  have hC : Nat.card (Quotient (curvePoints B B' (hP.liftMate hμ))) =
      countClasses 24 (classMatrix 24 ((F.curvePairs π μ ++ F.wayPairs π E).map
        (Prod.map Fin.val Fin.val))) + missedClasses D B F v base (IsStopPoint D B v) := by
    refine (Nat.card_congr (Quotient.congr
      (ra := Setoid.comap (hP.pointEquiv φ) _) (hP.pointEquiv φ) fun _ _ => Iff.rfl)).symm.trans
      (Eq.trans ?_ (card_twoLevels (π := π) hclass hside
        (fun y hy => ?_) fun x hx => ?_))
    · exact congrArg (fun s => Nat.card (Quotient s)) (hP.comap_curvePoints φ hμ)
    · obtain ⟨z, hz, hxz⟩ := (hstop _).2 ⟨y, rfl, hy⟩
      exact ⟨_, hxz, z, rfl, hz⟩
    · obtain ⟨_, hxz, z, rfl, hz⟩ := hx
      exact .inl ((hstop x).1 ⟨z, hz, hxz⟩)
  have hR : Nat.card (Quotient
        (curvePoints B B' (hP.liftMate hμ) ⊔ EqvGen.setoid (hP.joinedPoints φ all))) =
      countClasses 24 (classMatrix 24 ((F.curvePairs π μ ++ π.joinPairs all ++ F.wayPairs π E).map
          (Prod.map Fin.val Fin.val))) +
        missedClasses D B F v base (IsJoinedPoint false F v base) := by
    refine (Nat.card_congr (Quotient.congr
      (ra := Setoid.comap (hP.pointEquiv φ) _) (hP.pointEquiv φ) fun _ _ => Iff.rfl)).symm.trans
      (Eq.trans ?_ (card_twoLevels (π := π) hclass
        (fun x => List.mem_append_left _ (hside x)) (fun y _ => ?_) fun x hx => ?_))
    · exact congrArg (fun s => Nat.card (Quotient s)) (hP.comap_regions φ hμ all)
    · exact ⟨_, Setoid.refl' _ _, .inr fun x hx h =>
        hx (cornerSlot_injective (Sum.inl.inj h) ▸ (F.wayOut_spec y).1)⟩
    · by_cases ho : IsOut x
      · exact .inr ⟨ho, List.mem_append_right _ (List.mem_map.2 ⟨(false, x),
          List.mem_filter.2 ⟨mem_allPlaces _, by simp [ho]⟩, rfl⟩)⟩
      · obtain ⟨P, hxP, hP'⟩ := hx
        rcases hP.lower.eq_of_cutSetoid_side ho hxP with rfl | rfl
        · exact absurd rfl (hP'.resolve_left Bool.false_ne_true x ho)
        · exact absurd rfl
            (hP'.resolve_left Bool.false_ne_true (side x) fun h => ho (isOut_side.1 h))
  obtain ⟨h₀, h₁⟩ := hP.card_isDisorientedAt
  have hsides : Fintype.card (BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' B')) =
        F.numLocalSides π + 8 * (Finset.univ.filter (IsOuterMark D B v)).card := by
    show Fintype.card ((StateMark D B ⊕ StateMark D' B') × Bool) = _
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Frame.numLocalSides, h₀, h₁]
    ring
  rw [four_mul_eulerChar_stateSurface_curves, hJ, hC, hR, hsides, Frame.bracket]
  push_cast
  ring

end IsFramedPair

end Canon.ClarkMorrisonWalker

import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleRegions

/-!
# The surfaces between states of two triangles are coloured

A colouring canonical at the oriented resolution is, at the corners of a triangle, a shading of
the faces. So it carries over to the second triangle, and colours the surface between two states
of which the seams lead on local strands with the fringe on faces of one colour.

## Main results

* `ClarkMorrisonWalker.isColouredBy_stateSurface_of_ne`: colours kept by seams and links;
* `ClarkMorrisonWalker.IsFramedPair.exists_colour`: a colouring of the second diagram;
* `ClarkMorrisonWalker.IsFramedPair.isColouredBy`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

theorem eqvGen_of_linkPiece_eq {S T : DisorientedSmoothing} {Z : Type} [Fintype Z] [DecidableEq Z]
    {seamOf : S.Mark ⊕ T.Mark → Z} {link : SurfaceAtom S T Z → SurfaceAtom S T Z → Prop}
    {a b : SurfaceAtom S T Z} (h : linkPiece seamOf link a = linkPiece seamOf link b) :
    EqvGen (fun u v => IntervalStep seamOf u v ∨ link u v) a b := by
  have hb : b ∈ linkPiece seamOf link a :=
    h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, EqvGen.refl _⟩
  exact (Finset.mem_filter.1 hb).2

/-- A surface between states is coloured by colourings that change at their marks and that the two
ends of each seam and of each link share. -/
theorem isColouredBy_stateSurface_of_ne
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hne : ∀ c, IsDisorientedAt D B c → k (inl (c, 0)) ≠ k (inl (c, 2)))
    (hne' : ∀ c, IsDisorientedAt D' B' c → k' (inl (c, 0)) ≠ k' (inl (c, 2)))
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' → Sum.elim k k' z = Sum.elim k k' z')
    (hseam : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
      Sum.elim k k' (sidePoint (mate x.1, x.2)) = Sum.elim k k' (sidePoint x)) :
    (stateSurface h join).IsColouredBy (stateColour k B) (stateColour k' B') := by
  set K := Sum.elim k k'
  let c : PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B') → Bool :=
    fun z => K (sidePoint (z.1, true))
  let col := atomColour (stateColour k B) (stateColour k' B') c
  have hc : ∀ m, c (h.seamOf m) = K (sidePoint (m, true)) := by
    intro m
    rcases (h.seamOf_eq_iff m (h.seamOf m)).1 rfl with e | e
    · exact congrArg (fun m => K (sidePoint (m, true))) e.symm
    · rw [e, h.seamOf_eq_iff _ (h.seamOf m) |>.2 (.inr rfl)]
      exact (hseam ((h.seamOf m).1, true)).symm
  have hcell : ∀ a, col (endAtom B B' h.seamOf a) =
      Sum.elim (stateColour k B) (stateColour k' B') a := by
    rintro ((_ | ⟨m, b⟩) | (_ | ⟨m, b⟩))
    · rfl
    · show (bif b then c (h.seamOf (inl m)) else !c (h.seamOf (inl m))) =
        stateColour k B (inr (m, b))
      have e : c (h.seamOf (inl m)) = stateColour k B (inr (m, true)) :=
        (hc (inl m)).trans (stateColour_eq hk (liesOn_markSlot (m, true))).symm
      cases b
      · exact (congrArg (!·) e).trans (stateColour_mark_not_of_ne hk (hne _ m.1.2) true).symm
      · exact e
    · rfl
    · show (bif b then c (h.seamOf (inr m)) else !c (h.seamOf (inr m))) =
        stateColour k' B' (inr (m, b))
      have e : c (h.seamOf (inr m)) = stateColour k' B' (inr (m, true)) :=
        (hc (inr m)).trans (stateColour_eq hk' (liesOn_markSlot (m, true))).symm
      cases b
      · exact (congrArg (!·) e).trans (stateColour_mark_not_of_ne hk' (hne' _ m.1.2) true).symm
      · exact e
  have hend : ∀ z a, EndLiesOn B B' z a →
      Sum.elim (stateColour k B) (stateColour k' B') a = K z := by
    rintro (P | P) (a | a) hz <;> simp only [EndLiesOn] at hz
    · exact stateColour_eq hk hz
    · exact stateColour_eq hk' hz
  refine ⟨c, fun R hR a ha b hb => ?_, fun m b => hcell (inl (inr (m, b))),
    fun m b => hcell (inr (inr (m, b)))⟩
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hR
  have hab := ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  refine Setoid.ker_def.1 (Setoid.eqvGen_le (s := Setoid.ker col) ?_
    (eqvGen_of_linkPiece_eq hab))
  rintro u v (⟨⟨m | m, b⟩, rfl, rfl⟩ | ⟨p, q, a, b, hpq, hp, hq, rfl, rfl⟩)
  · refine (hcell (inl (inr (m, b)))).trans
      (Eq.trans ?_ (hcell (inl (inr (stateInterval (m, b))))).symm)
    exact (stateColour_eq hk (liesOn_markSlot (m, b))).trans
      ((colour_eq_of_cutSetoid hk (cutSetoid_interval (m, b))).trans
        (stateColour_eq hk (liesOn_markSlot _)).symm)
  · refine (hcell (inr (inr (m, b)))).trans
      (Eq.trans ?_ (hcell (inr (inr (stateInterval (m, b))))).symm)
    exact (stateColour_eq hk' (liesOn_markSlot (m, b))).trans
      ((colour_eq_of_cutSetoid hk' (cutSetoid_interval (m, b))).trans
        (stateColour_eq hk' (liesOn_markSlot _)).symm)
  · exact (hcell a).trans ((hend p a hp).trans ((hjoin p q hpq).trans
      ((hend q b hq).symm.trans (hcell b).symm)))

/-- A surface between states is coloured by canonical colourings that the two ends of each seam
and of each link share. -/
theorem isColouredBy_stateSurface_of_forall
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' → Sum.elim k k' z = Sum.elim k k' z')
    (hseam : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
      Sum.elim k k' (sidePoint (mate x.1, x.2)) = Sum.elim k k' (sidePoint x)) :
    (stateSurface h join).IsColouredBy (stateColour k B) (stateColour k' B') :=
  isColouredBy_stateSurface_of_ne h hk.toIsColoured hk'.toIsColoured (fun c _ => hk.ne c)
    (fun c _ => hk'.ne c) hjoin hseam

variable {F : Frame} {π : Pair} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}

/-- At the corners a colouring canonical at the oriented resolution is the shading or its
opposite. -/
theorem IsFramedEnd.exists_colour_cornerSlot {h : Bool} (hE : IsFramedEnd D B F π h v base)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k) :
    ∃ c, ∀ x, k (inl (cornerSlot F.clockwise v base x)) = xor c (F.colour π (h, x)) := by
  let f : Slot → Bool := fun x =>
    xor (k (inl (cornerSlot F.clockwise v base x))) (F.colour π (h, x))
  have key : ∀ (ε p sl : Bool) (b r : Fin 4) (K : Fin 4 → Bool),
      (∀ s, K ((if (!p) = true then ![3, 2, 1, 0] else ![1, 0, 3, 2]) s) = K s) → K 0 ≠ K 2 →
      let col : Fin 4 → Bool := fun r =>
        xor sl (xor (decide ((orientSlot ε r : ℕ) % 2 = 1))
          (!(![false, p, true, !p] (b + orientSlot ε r) : Bool)))
      xor (K (b + orientSlot ε (r + 1))) (col (r + 1)) =
        xor (K (b + orientSlot ε r)) (col r) := by
    decide +kernel
  have hstep : ∀ j r, f (j, r + 1) = f (j, r) := by
    intro j r
    have hcol : ∀ s, F.colour π (h, j, s) = xor (h && π.slid)
        (xor (decide ((orientSlot F.clockwise s : ℕ) % 2 = 1))
          (!(![false, D.isPositive (v j), true, !D.isPositive (v j)]
            (base j + orientSlot F.clockwise s) : Bool))) := fun s => by
      rw [Frame.colour, ← hE.isOutgoing_eq (j, s)]
      rfl
    simp only [f, hcol]
    refine key F.clockwise (D.isPositive (v j)) (h && π.slid) (base j) r
      (fun s => k (inl (v j, s))) (fun s => ?_) (hk.ne (v j))
    refine Eq.trans ?_ (hk.smoothPartner (v j, s))
    cases hp : D.isPositive (v j) <;> simp [UnorientedDiagram.smoothPartner, hp]
  have hside : ∀ x, ¬IsOut x → f (side x) = f x := by
    intro x hx
    have hcol : ∀ (F : Frame) (h s : Bool) (x : Slot),
        F.colour ⟨s, fun _ => false, fun _ => false⟩ (h, side x) =
          F.colour ⟨s, fun _ => false, fun _ => false⟩ (h, x) := by
      decide +kernel
    show xor (k (inl (cornerSlot F.clockwise v base (side x)))) (F.colour π (h, side x)) = _
    rw [← hE.edge_eq x hx, hk.edge]
    exact congrArg _ (hcol F h π.slid x)
  refine ⟨f (0, 0), fun x => ?_⟩
  have hr : ∀ j r, f (j, r) = f (j, 0) := by
    intro j r
    fin_cases r
    exacts [rfl, hstep j 0, (hstep j 1).trans (hstep j 0),
      (hstep j 2).trans ((hstep j 1).trans (hstep j 0))]
  have hj : ∀ j, f (j + 1, 0) = f (j, 0) := fun j =>
    (congrArg f (show side (j, 1) = (j + 1, 0) by simp [side]).symm).trans
      ((hside (j, 1) (by simp [IsOut])).trans (hr j 1))
  have hall : f x = f (0, 0) := by
    obtain ⟨j, r⟩ := x
    rw [hr]
    fin_cases j
    exacts [rfl, hj 0, (hj 1).trans (hj 0)]
  rw [← hall]
  simp [f]

variable {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)

theorem colour_across {y : Slot} (hy : IsOut y) :
    F.colour π (true, π.across y) = F.colour π (false, y) :=
  (by decide +kernel : ∀ (F : Frame) (s : Bool) (y : Slot), IsOut y →
    F.colour ⟨s, fun _ => false, fun _ => false⟩
        (true, Pair.across ⟨s, fun _ => false, fun _ => false⟩ y) =
      F.colour ⟨s, fun _ => false, fun _ => false⟩ (false, y)) F π.slid y hy

include hP

/-- A colouring of the second diagram that agrees with one of the first at the points joined
across. -/
theorem exists_colour
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k) :
    ∃ k' : PointColouring D',
      IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k' ∧
        ∀ P, IsJoinedPoint false F v base P → k' (Sum.map G φ P) = k P := by
  obtain ⟨c, hc⟩ := hP.lower.exists_colour_cornerSlot hk
  let slot' : Slot → MarkedPoint D'.toUnorientedDiagram :=
    fun x => inl (cornerSlot F.clockwise v' base' x)
  have hinj : Injective slot' := fun x y hxy => cornerSlot_injective (Sum.inl.inj hxy)
  let k' : PointColouring D' := Function.extend slot' (fun x => xor c (F.colour π (true, x)))
    (fun Q => k (Sum.map G.symm φ.symm Q))
  have hat : ∀ x, k' (slot' x) = xor c (F.colour π (true, x)) := fun x => hinj.extend_apply _ _ x
  have hoff : ∀ P, IsJoinedPoint false F v base P → k' (Sum.map G φ P) = k P := by
    rintro (z | i) hj
    · by_cases hz : ∃ j, v j = z.1
      · obtain ⟨y, hy⟩ := exists_cornerSlot_eq F.clockwise v base hz.choose_spec
        have hout : IsOut y := by
          rcases hj with hj | hj
          · exact absurd hj Bool.false_ne_true
          · exact not_not.1 fun h' => hj y h' (congrArg inl hy.symm)
        subst hy
        refine (congrArg k' ?_).trans ((hat (π.across y)).trans
          ((congrArg (xor c) (colour_across hout)).trans (hc y).symm))
        exact congrArg inl (hP.map_corner y)
      · rw [show k' (Sum.map G φ (inl z)) = k (Sum.map G.symm φ.symm (inl (G z))) from
          Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => ?_]
        · simp
        · refine hP.forall_ne_map (c := z.1) (not_exists.1 hz) x.1 ?_
          exact (congrArg Prod.fst (Sum.inl.inj hx)).trans
            (congrArg Prod.fst (hP.map_outer z.1 z.2 (not_exists.1 hz)))
    · rw [show k' (Sum.map G φ (inr i)) = k (Sum.map G.symm φ.symm (inr (φ i))) from
        Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => Sum.inl_ne_inr hx]
      simp
  have hcase : ∀ z : Fin D'.numCrossings × Fin 4, (∃ x, cornerSlot F.clockwise v' base' x = z) ∨
      ∃ w, G w = z ∧ ∀ j, v j ≠ w.1 := by
    intro z
    by_cases hz : ∃ j, v' j = z.1
    · exact .inl (exists_cornerSlot_eq F.clockwise v' base' hz.choose_spec)
    · have hw := hP.forall_ne_symm (not_exists.1 hz)
      refine .inr ⟨(e.symm z.1, z.2), ?_, hw⟩
      rw [hP.map_outer _ _ hw, e.apply_symm_apply]
  have hjoined : ∀ {w : Fin D.numCrossings × Fin 4}, (∀ j, v j ≠ w.1) →
      IsJoinedPoint false F v base (inl w) := fun hw =>
    .inr fun x _ h => hw x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm
  refine ⟨k', ⟨⟨fun z => ?_, fun z => ?_⟩, fun d => ?_⟩, hoff⟩
  · rcases hcase z with ⟨x, rfl⟩ | ⟨w, rfl, hw⟩
    · by_cases hx : IsOut x
      · have hw : ∃ y, IsOut y ∧ π.across y = x := by
          refine ⟨π.across x, ?_, ?_⟩ <;> unfold Pair.across <;> split_ifs <;>
            simp [isOut_slide, slide_slide, hx]
        obtain ⟨y, hy, rfl⟩ := hw
        rw [← hP.map_corner, ← hP.map_edge]
        refine (hoff (inl _) (.inr fun x' hx' hxy => ?_)).trans
          ((hk.edge _).trans (hoff (inl _) (.inr fun x' hx' hxy => ?_)).symm)
        · have := congrArg D.edge (Sum.inl.inj hxy)
          rw [D.edge_edge, hP.lower.edge_eq x' hx'] at this
          exact absurd (isOut_side.1 (cornerSlot_injective this ▸ hy)) hx'
        · exact absurd (cornerSlot_injective (Sum.inl.inj hxy) ▸ hy) hx'
      · rw [hP.upper.edge_eq x hx]
        refine (hat _).trans (Eq.trans ?_ (hat x).symm)
        exact congrArg (xor c) ((by decide +kernel : ∀ (F : Frame) (s : Bool) (x : Slot),
          F.colour ⟨s, fun _ => false, fun _ => false⟩ (true, side x) =
            F.colour ⟨s, fun _ => false, fun _ => false⟩ (true, x)) F π.slid x)
    · rw [← hP.map_edge]
      refine (hoff (inl _) (.inr fun x hx h => ?_)).trans
        ((hk.edge w).trans (hoff (inl w) (hjoined hw)).symm)
      have := congrArg D.edge (Sum.inl.inj h)
      rw [D.edge_edge, hP.lower.edge_eq x hx] at this
      exact hw (side x).1 (congrArg Prod.fst this).symm
  · rcases hcase z with ⟨⟨j, r⟩, rfl⟩ | ⟨w, rfl, hw⟩
    · have key : ∀ (ε p sl : Bool) (b r : Fin 4),
          let col : Fin 4 → Bool := fun r =>
            xor sl (xor (decide ((orientSlot ε r : ℕ) % 2 = 1))
              (!(![false, p, true, !p] (b + orientSlot ε r) : Bool)))
          col (orientSlot ε ((if (!p) = true then ![3, 2, 1, 0] else ![1, 0, 3, 2])
            (b + orientSlot ε r) - b)) = col r := by
        decide +kernel
      have hcol : ∀ s, F.colour π (true, j, s) = xor π.slid
          (xor (decide ((orientSlot F.clockwise s : ℕ) % 2 = 1))
            (!(![false, D'.isPositive (v' j), true, !D'.isPositive (v' j)]
              (base' j + orientSlot F.clockwise s) : Bool))) := fun s => by
        rw [Frame.colour, ← hP.upper.isOutgoing_eq (j, s), Bool.true_and]
        rfl
      have hpartner : D'.smoothPartner (Finset.univ.filter fun c => D'.isPositive c = false)
          (cornerSlot F.clockwise v' base' (j, r)) =
          cornerSlot F.clockwise v' base' (j, orientSlot F.clockwise
            ((if (!D'.isPositive (v' j)) = true then ![3, 2, 1, 0] else ![1, 0, 3, 2])
              (base' j + orientSlot F.clockwise r) - base' j)) := by
        refine Prod.ext rfl ?_
        cases hp : D'.isPositive (v' j) <;>
          simp [UnorientedDiagram.smoothPartner, cornerSlot, hp, orientSlot_orientSlot]
      rw [hpartner]
      refine (hat _).trans (Eq.trans ?_ (hat _).symm)
      rw [hcol, hcol]
      exact congrArg (xor c) (key _ _ _ _ _)
    · rw [show D'.smoothPartner _ (G w) = G (D.smoothPartner _ w) from
        hP.orientedPartner_map hw w.2]
      exact (hoff (inl _) (hjoined (w := orientedPartner D w) hw)).trans
        ((hk.smoothPartner w).trans (hoff (inl w) (hjoined hw)).symm)
  · by_cases hd : ∃ j, v' j = d
    · obtain ⟨j, rfl⟩ := hd
      have key : ∀ (ε p sl c : Bool) (b : Fin 4),
          let col : Fin 4 → Bool := fun r =>
            xor sl (xor (decide ((orientSlot ε r : ℕ) % 2 = 1))
              (!(![false, p, true, !p] (b + orientSlot ε r) : Bool)))
          xor c (col (orientSlot ε (0 - b))) ≠ xor c (col (orientSlot ε (2 - b))) := by
        decide +kernel
      have hval : ∀ s, k' (inl (v' j, s)) =
          xor c (F.colour π (true, j, orientSlot F.clockwise (s - base' j))) := fun s => by
        refine Eq.trans (congrArg k' (congrArg inl ?_)) (hat _)
        exact Prod.ext rfl (by simp [cornerSlot, orientSlot_orientSlot])
      have hcol : ∀ s, F.colour π (true, j, s) = xor π.slid
          (xor (decide ((orientSlot F.clockwise s : ℕ) % 2 = 1))
            (!(![false, D'.isPositive (v' j), true, !D'.isPositive (v' j)]
              (base' j + orientSlot F.clockwise s) : Bool))) := fun s => by
        rw [Frame.colour, ← hP.upper.isOutgoing_eq (j, s), Bool.true_and]
        rfl
      rw [hval, hval, hcol, hcol]
      exact key _ _ _ _ _
    · have hw := hP.forall_ne_symm (not_exists.1 hd)
      have hG : ∀ s, k' (inl (d, s)) = k (inl (e.symm d, s)) := fun s => by
        refine Eq.trans (congrArg k' (congrArg inl ?_)) (hoff (inl _) (hjoined hw))
        rw [hP.map_outer _ _ hw, e.apply_symm_apply]
      rw [hG, hG]
      exact hk.ne _

/-- Seams on local strands with the fringe on faces of one colour give a coloured surface. -/
theorem isColouredBy {μ : Mark → Mark} (hμ : F.IsMarkPairing π μ)
    (hcolour : ∀ m, F.IsMark π m → ∀ b,
      F.colour π (F.markSide π (μ m) b) = F.colour π (F.markSide π m b))
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ P, IsJoinedPoint false F v base P → k' (Sum.map G φ P) = k P)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z') :
    (stateSurface (hP.isSeamPairing_liftMate hμ) join).IsColouredBy
      (stateColour k B) (stateColour k' B') := by
  obtain ⟨c, hc⟩ := hP.lower.exists_colour_cornerSlot hk
  obtain ⟨c', hc'⟩ := hP.upper.exists_colour_cornerSlot hk'
  have hcc : c' = c := by
    have hout : IsOut ((0, 2) : Slot) := by decide
    have h := hkk (inl (cornerSlot F.clockwise v base (0, 2))) (.inr fun x hx he =>
      hx (cornerSlot_injective (Sum.inl.inj he) ▸ hout))
    rw [Sum.map_inl, hP.map_corner, hc', hc, colour_across hout] at h
    exact (by decide : ∀ a b c : Bool, xor a c = xor b c → a = b) _ _ _ h
  subst hcc
  have hplace : ∀ x : Place, Sum.elim k k' (Sum.map inl inl (hP.placeSlot x)) =
      xor c' (F.colour π x) := by
    rintro ⟨_ | _, x⟩
    exacts [hc x, hc' x]
  refine isColouredBy_stateSurface_of_forall _ hk hk' (fun z z' hz => ?_) ?_
  · obtain ⟨P, hP', rfl, rfl⟩ := (hjoin z z').1 hz
    exact (hkk P hP').symm
  · rintro ⟨z, b⟩
    rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
    · rw [hP.liftMate_liftedMark hμ, hP.sidePoint_liftedMark, hP.sidePoint_liftedMark, hplace,
        hplace, hcolour m.1 m.2]
    · rw [hP.liftMate_inl hμ hm]
      refine Eq.trans (congrArg k' ?_) (hkk (inl _) (.inr fun x _ h =>
        hm x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm))
      refine congrArg inl (Eq.trans ?_ (hP.map_outer _ (markSlot D B m b).2 hm).symm)
      exact Prod.ext rfl (by simp [markSlot, hP.isPositive_eq _ hm])
    · rw [hP.liftMate_inr hμ hm]
      have hm' := hP.forall_ne_symm hm
      let w : StateMark D B := (⟨e.symm m.1.1, (hP.isDisorientedAt_iff _ hm').1
        (by simpa using m.1.2)⟩, m.2)
      refine Eq.trans (hkk (inl (markSlot D B w b)) (.inr fun x _ h =>
        hm' x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm)).symm (congrArg k' ?_)
      refine congrArg inl ((hP.map_outer _ _ hm').trans (Prod.ext (e.apply_symm_apply _) ?_))
      have := hP.isPositive_eq _ hm'
      rw [e.apply_symm_apply] at this
      simp [markSlot, w, this]

end IsFramedPair

end Canon.ClarkMorrisonWalker

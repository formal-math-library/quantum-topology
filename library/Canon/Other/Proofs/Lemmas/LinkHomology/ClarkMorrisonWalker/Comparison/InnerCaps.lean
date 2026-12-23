import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamDiscs
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TriangleCover

/-!
# Caps between two corners at the inner colours

Let the strands of the sides of a triangle run round it and let a state be disoriented at two of
its corners and nowhere else. Then an interval along the sides joins the two marks inside. So a
surface between two such states, with caps between those corners at both ends and joins at points
off the triangles, has at the inner colours one true disc at each of its four seams.

## Main results

* `ClarkMorrisonWalker.IsFramedEnd.stateInterval_eq`;
* `ClarkMorrisonWalker.hasWeight_stateSurface_innerCaps`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair} {h h' : Bool}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {j : Fin 3}

/-- An interval along the sides: one side, or two with an arc of the oriented resolution between. -/
theorem IsFramedEnd.stateInterval_eq (hE : IsFramedEnd D B F π h v base) {k k' : Fin 3}
    (hk : IsDisorientedAt D B (v k)) (hk' : IsDisorientedAt D B (v k')) (hne : k' ≠ k)
    {t t' b b' : Bool} {x : Slot}
    (hx : (F.markSide π (h, k, t) b).2 = x) (hin : ¬IsOut x)
    (hy : (F.markSide π (h, k', t') b').2 = side x ∨
      ¬F.IsDisoriented π h (side x).1 ∧ ¬IsOut (partner (π.state h) (side x)) ∧
        (F.markSide π (h, k', t') b').2 = side (partner (π.state h) (side x))) :
    stateInterval ((⟨v k, hk⟩, t), b) = ((⟨v k', hk'⟩, t'), b') := by
  refine (existsUnique_stateInterval _).unique (stateInterval_spec _) ⟨fun e => hne ?_, ?_⟩
  · exact v.injective (congrArg Prod.fst e)
  · rw [hE.markSlot_eq hk t b, hE.markSlot_eq hk' t' b', hx]
    have hedge : StrandStep D B (cornerSlot F.clockwise v base x)
        (cornerSlot F.clockwise v base (side x)) := .inl (hE.edge_eq x hin)
    rcases hy with hy | ⟨hnd, hin', hy⟩ <;> rw [hy]
    · exact .rel _ _ hedge
    · refine .trans _ _ _ (.rel _ _ hedge) (.trans _ _ _ (.rel _ _ (.inr ?_))
        (.rel _ _ (.inl (hE.edge_eq _ hin'))))
      exact (if_neg fun e => hnd ((hE.isDisorientedAt_iff _).1 e)).trans
        (hE.smoothPartner_eq (side x))

/-- The states that are disoriented at the corners other than `j`, if the strands run round. -/
abbrev capStates (sl : Bool) (j : Fin 3) : Pair :=
  ⟨sl, fun i => decide (i ≠ j), fun i => decide (i ≠ j)⟩

/-- The frame read at two caps: with the strands running round, the side of a mark inside the
triangle leads along the sides to that of the other mark. -/
theorem markSide_capStates : ∀ (sl : Bool) (F : Frame), (∀ k, F.forward k = F.forward 0) →
    ∀ (h : Bool) (j k : Fin 3), (F.IsDisoriented (capStates sl j) h k ↔ k ≠ j) ∧
      (k ≠ j → ∀ t b,
        (IsOut (F.markSide (capStates sl j) (h, -j - k, !t) b).2 ↔
          IsOut (F.markSide (capStates sl j) (h, k, t) b).2) ∧
        (¬IsOut (F.markSide (capStates sl j) (h, k, t) b).2 →
          (F.markSide (capStates sl j) (h, -j - k, !t) b).2 =
              side (F.markSide (capStates sl j) (h, k, t) b).2 ∨
            ¬F.IsDisoriented (capStates sl j) h
                (side (F.markSide (capStates sl j) (h, k, t) b).2).1 ∧
              ¬IsOut (partner ((capStates sl j).state h)
                (side (F.markSide (capStates sl j) (h, k, t) b).2)) ∧
              (F.markSide (capStates sl j) (h, -j - k, !t) b).2 =
                side (partner ((capStates sl j).state h)
                  (side (F.markSide (capStates sl j) (h, k, t) b).2)))) := by
  decide +kernel

/-- The corner other than two is off the first. -/
theorem neg_sub_ne : ∀ j k : Fin 3, k ≠ j → -j - k ≠ j ∧ -j - k ≠ k := by
  decide

namespace IsFramedEnd

variable {sl : Bool} (hE : IsFramedEnd D B F (capStates sl j) h v base)
  (hF : ∀ k, F.forward k = F.forward 0)

include hE hF

/-- The disoriented corners. -/
theorem isDisorientedAt_capStates (k : Fin 3) : IsDisorientedAt D B (v k) ↔ k ≠ j :=
  (hE.isDisorientedAt_iff k).trans (markSide_capStates sl F hF h j k).1

/-- At both ends of a cap the side inside has one colour, and the interval there follows it. -/
theorem innerColour_cap {k : Fin 3} (hk : IsDisorientedAt D B (v k))
    (hk' : IsDisorientedAt D B (v (-j - k))) (t b : Bool) :
    innerColour F v base (inl (markSlot D B (⟨_, hk'⟩, !t) b)) =
        innerColour F v base (inl (markSlot D B (⟨_, hk⟩, t) b)) ∧
      (innerColour F v base (inl (markSlot D B (⟨_, hk⟩, t) b)) = true →
        stateInterval ((⟨_, hk⟩, t), b) = ((⟨_, hk'⟩, !t), b)) := by
  have hkj := (hE.isDisorientedAt_capStates hF k).1 hk
  obtain ⟨hout, hint⟩ := (markSide_capStates sl F hF h j k).2 hkj t b
  rw [hE.markSlot_eq hk t b, hE.markSlot_eq hk' (!t) b]
  refine ⟨(innerColour_cornerSlot _).trans
    ((congrArg (!·) (decide_eq_decide.2 hout)).trans (innerColour_cornerSlot _).symm),
    fun hsp => ?_⟩
  have hin : ¬IsOut _ := fun ho => Bool.false_ne_true
    ((congrArg (!·) (decide_eq_true ho)).symm.trans ((innerColour_cornerSlot _).symm.trans hsp))
  exact hE.stateInterval_eq hk hk' (neg_sub_ne j k hkj).2 rfl hin (hint hin)

/-- No circle is inside. -/
theorem stateColour_innerColour_circle (s : (disorientedSmoothing D B).Circle) :
    stateColour (innerColour F v base) B (inl s) = false := by
  have hk := hE.isColoured_innerColour hF
  rcases s with ⟨S, hS⟩ | i
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    have hz : z ∈ closureUnder D.edge (markStop D B) z := mem_closure_of_strandStep (.refl z)
    by_cases hc : ∃ k, v k = z.1
    · obtain ⟨w, rfl⟩ := exists_cornerSlot_eq F.clockwise v base hc.choose_spec
      have hnear : ReachesOut ((capStates sl j).state h) := by
        cases h <;> exact (by decide : ∀ j : Fin 3, ReachesOut fun i => decide (i ≠ j)) j
      obtain ⟨y, hy, hwy⟩ := hE.exists_isOut hnear w
      refine (stateColour_eq (a := inl (inl ⟨_, hS⟩)) hk
        (p := inl (cornerSlot F.clockwise v base y))
        ⟨_, (mem_unmarkedCircle_of_eqvGen hS hwy).1 hz, rfl⟩).trans ?_
      rw [innerColour_cornerSlot, decide_eq_true hy]
      rfl
    · exact (stateColour_eq (a := inl (inl ⟨_, hS⟩)) hk (p := inl z) ⟨z, hz, rfl⟩).trans
        (innerColour_of_forall_ne (not_exists.1 hc))
  · exact (stateColour_eq (B := B) (a := inl (inr i)) hk (p := inr i) rfl).trans
      (decide_eq_false fun ⟨_, _, e⟩ => Sum.inr_ne_inl e)

/-- There are two marked crossings. -/
theorem card_capStates (hout : ∀ x, IsDisorientedAt D B x → ∃ k, v k = x) :
    Fintype.card {c // IsDisorientedAt D B c} = 2 := by
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun c => IsDisorientedAt D B c) =
        (Finset.univ.filter (· ≠ j)).map v from Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hx => ?_, fun ⟨k, hk, e⟩ => e ▸ (hE.isDisorientedAt_capStates hF k).2 hk⟩
      obtain ⟨k, rfl⟩ := hout x hx
      exact ⟨k, (hE.isDisorientedAt_capStates hF k).1 hx, rfl⟩,
    Finset.card_map]
  exact (by decide : ∀ j : Fin 3, (Finset.univ.filter (· ≠ j)).card = 2) j

end IsFramedEnd

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {join : EndPoint D D' → EndPoint D D' → Prop}

/-- **Caps at both ends have true degree eight at the inner colours**: a disc of degree two at
each of the four seams. -/
theorem hasWeight_stateSurface_innerCaps
    (hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hE : IsFramedEnd D B F π h v base) (hE' : IsFramedEnd D' B' F π h' v' base')
    (hF : ∀ k, F.forward k = F.forward 0)
    (hπ : π.lower = (fun i => decide (i ≠ j)) ∧ π.upper = fun i => decide (i ≠ j))
    (hout : ∀ x, IsDisorientedAt D B x → ∃ k, v k = x)
    (hout' : ∀ x, IsDisorientedAt D' B' x → ∃ k, v' k = x)
    (hcap : ∀ k, k ≠ j → ∀ (hk : IsDisorientedAt D B (v k))
      (hk' : IsDisorientedAt D B (v (-j - k))) (t : Bool),
      mate (inl (⟨_, hk⟩, t)) = inl (⟨_, hk'⟩, !t))
    (hcap' : ∀ k, k ≠ j → ∀ (hk : IsDisorientedAt D' B' (v' k))
      (hk' : IsDisorientedAt D' B' (v' (-j - k))) (t : Bool),
      mate (inr (⟨_, hk⟩, t)) = inr (⟨_, hk'⟩, !t))
    (hjoin : ∀ z z', join z z' →
      Sum.elim (innerColour F v base) (innerColour F v' base') z = false ∧
        Sum.elim (innerColour F v base) (innerColour F v' base') z' = false) :
    (stateSurface hm join).HasWeight (stateColour (innerColour F v base) B)
      (stateColour (innerColour F v' base') B') 1 8 := by
  obtain ⟨sl, lo, up⟩ := π
  obtain ⟨rfl, rfl⟩ : lo = _ ∧ up = _ := hπ
  set g := innerColour F v base
  set g' := innerColour F v' base'
  have hk := hE.isColoured_innerColour hF
  have hk' := hE'.isColoured_innerColour hF
  have hpair : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
      Sum.elim g g' (sidePoint (mate x.1, x.2)) = Sum.elim g g' (sidePoint x) ∧
        (Sum.elim g g' (sidePoint x) = true →
          boundaryInterval _ _ x = (mate x.1, x.2)) := by
    rintro ⟨⟨⟨x, hx⟩, t⟩ | ⟨⟨x, hx⟩, t⟩, b⟩
    · obtain ⟨k, rfl⟩ := hout x hx
      have hkj := (hE.isDisorientedAt_capStates hF k).1 hx
      have hx' := (hE.isDisorientedAt_capStates hF _).2 (neg_sub_ne j k hkj).1
      obtain ⟨hc, hint⟩ := hE.innerColour_cap hF hx hx' t b
      have e := hcap k hkj hx hx' t
      refine ⟨(congrArg (fun z => Sum.elim g g' (sidePoint (z, b))) e).trans hc, fun hsp => ?_⟩
      exact Eq.trans (congrArg (fun z : StateMark D B × Bool =>
          ((inl z.1, z.2) : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')))
          (hint hsp)) (congrArg (fun z => ((z, b) : BoundarySide _ _)) e.symm)
    · obtain ⟨k, rfl⟩ := hout' x hx
      have hkj := (hE'.isDisorientedAt_capStates hF k).1 hx
      have hx' := (hE'.isDisorientedAt_capStates hF _).2 (neg_sub_ne j k hkj).1
      obtain ⟨hc, hint⟩ := hE'.innerColour_cap hF hx hx' t b
      have e := hcap' k hkj hx hx' t
      refine ⟨(congrArg (fun z => Sum.elim g g' (sidePoint (z, b))) e).trans hc, fun hsp => ?_⟩
      exact Eq.trans (congrArg (fun z : StateMark D' B' × Bool =>
          ((inr z.1, z.2) : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')))
          (hint hsp)) (congrArg (fun z => ((z, b) : BoundarySide _ _)) e.symm)
  have hcol : (stateSurface hm join).IsColouredBy (stateColour g B) (stateColour g' B') :=
    isColouredBy_stateSurface_of_ne hm hk hk'
      (fun x hx => by obtain ⟨k, rfl⟩ := hout x hx; exact innerColour_ne k)
      (fun x hx => by obtain ⟨k, rfl⟩ := hout' x hx; exact innerColour_ne k)
      (fun z z' h => (hjoin z z' h).1.trans (hjoin z z' h).2.symm) fun x => (hpair x).1
  have hend : ∀ {z a}, EndLiesOn B B' z a →
      Sum.elim (stateColour g B) (stateColour g' B') a = Sum.elim g g' z := by
    rintro (P | P) (a | a) hz <;> simp only [EndLiesOn] at hz
    exacts [stateColour_eq hk hz, stateColour_eq hk' hz]
  have hw := hasWeight_stateSurface_of_discs hcol (hE.stateColour_innerColour_circle hF)
    (hE'.stateColour_innerColour_circle hF) (fun x hx => ?_)
    fun z z' h a ha => ha.elim (fun ha => (hend ha).trans (hjoin z z' h).1)
      fun ha => (hend ha).trans (hjoin z z' h).2
  · convert hw using 1
    rw [card_pairingSeam, hE.card_capStates hF hout, hE'.card_capStates hF hout']
    norm_num
  · have hsp : Sum.elim g g' (sidePoint x) = true := by
      obtain ⟨m | m, b⟩ := x
      exacts [(stateColour_eq hk (liesOn_markSlot _)).symm.trans hx,
        (stateColour_eq hk' (liesOn_markSlot _)).symm.trans hx]
    rw [(hpair x).2 hsp]
    exact congrArg (fun z => inr (inr (z, x.2))) (hm.seamOf_mate x.1)

end Canon.ClarkMorrisonWalker

end

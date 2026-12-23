import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleJoins

/-!
# The labels of a surface between states

Let circles of the two states and a link of points generate the same classes as circles and the
links of a surface between the states, the two ends of each seam lying in one class. Then labels
of the ends extend over the surface exactly if they are constant on linked circles.

## Main results

* `ClarkMorrisonWalker.circleJoins_iff_linkClass_eq`;
* `ClarkMorrisonWalker.isLabelledBy_stateSurface_iff`, `ClarkMorrisonWalker.spans_stateSurface`;
* `ClarkMorrisonWalker.IsFramedPair.isLabelledBy_iff`: for seams along local strands.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The label of a circle or of a side of a mark, from one of circles and marks. -/
def cellLabel {S : DisorientedSmoothing} (a : S.Circle ⊕ S.Mark → Bool) :
    S.Circle ⊕ S.Mark × Bool → Bool :=
  a ∘ Sum.map id Prod.fst

variable (hD hD') in
/-- The links of circles that links of points induce. -/
abbrev circleLink
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (C : (stateSmoothing hD B).Circle) (C' : (stateSmoothing hD' B').Circle) : Prop :=
  ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'

variable {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}

/-- Points are joined exactly if their circles are linked. -/
theorem circleJoins_iff_linkClass_eq {z z' : EndPoint D D'} :
    circleJoins B B' R z z' ↔
      Cobordism.linkClass (circleLink hD hD' R) (endCircle hD hD' (B := B) (B' := B') z) =
        Cobordism.linkClass (circleLink hD hD' R) (endCircle hD hD' z') := by
  constructor
  · intro h
    refine Setoid.ker_def.1 (circleJoins_le
      (s := Setoid.ker fun z => Cobordism.linkClass (circleLink hD hD' R)
        (endCircle hD hD' (B := B) (B' := B') z)) ?_ (fun P Q h => Setoid.ker_def.2 ?_) h)
    · rintro (P | P) (P' | P') h <;>
        first | exact h.elim | refine Setoid.ker_def.2 (congrArg (Cobordism.linkClass _) ?_)
      · exact congrArg inl ((closedCircleOf_eq_iff hD P P').2 h)
      · exact congrArg (inr ∘ inl) ((closedCircleOf_eq_iff hD' P P').2 h)
    · exact Cobordism.linkClass_eq_of_link _ ⟨P, Q, h, rfl, rfl⟩
  · intro h
    let G : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → Quotient (circleJoins B B' R) :=
      Sum.elim (fun C => Quotient.mk _ (inl (surjInv (closedCircleOf_surjective hD) C)))
        (Sum.elim (fun C => Quotient.mk _ (inr (surjInv (closedCircleOf_surjective hD') C)))
          Fin.elim0)
    have hG : ∀ w, G (endCircle hD hD' w) = Quotient.mk (circleJoins B B' R) w := by
      rintro (P | P) <;> refine Quotient.sound (circleJoins_of_sameCircle ?_)
      · exact (closedCircleOf_eq_iff hD _ _).1 (surjInv_eq _ _)
      · exact (closedCircleOf_eq_iff hD' _ _).1 (surjInv_eq _ _)
    refine Quotient.exact ((hG z).symm.trans (Eq.trans ?_ (hG z')))
    refine Cobordism.label_eq_of_mem_linkClass _ ?_ ((Cobordism.linkClass_eq_iff _).1 h)
    rintro C C' ⟨p, q, hpq, rfl, rfl⟩
    exact (hG (inl p)).trans ((Quotient.sound (circleJoins_of_link hpq)).trans (hG (inr q)).symm)

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
  {join : EndPoint D D' → EndPoint D D' → Prop}
  {S : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
  (hjoin : ∀ z z', join z z' ↔ ∃ P Q, S P Q ∧ z = inl P ∧ z' = inr Q)
  (hclass : circleJoins B B' R = circleJoins B B' S)
  (hseam : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
    circleJoins B B' S (sidePoint (mate x.1, x.2)) (sidePoint x))
include hjoin hclass hseam

/-- Labels extend over the surface exactly if cells on linked circles have one label. -/
theorem isLabelledBy_stateSurface_iff
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' → Bool) :
    (stateSurface h join).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' (B := B) (B' := B') c) =
          Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' := by
  set lab := Sum.elim (cellLabel a) (cellLabel b)
  set Rel := fun u v => IntervalStep h.seamOf u v ∨
    ∃ p q x y, join p q ∧ EndLiesOn B B' p x ∧ EndLiesOn B B' q y ∧
      endAtom B B' h.seamOf x = u ∧ endAtom B B' h.seamOf y = v
  -- the label of a seam agrees with those of its marks
  have hcell : ∀ (c : PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B') → Bool),
      (∀ m, c (h.seamOf (inl m)) = a (inr m)) → (∀ m, c (h.seamOf (inr m)) = b (inr m)) →
        ∀ x, atomLabel a b c (endAtom B B' h.seamOf x) = lab x := by
    rintro c ha hb ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, ha m, rfl, hb m]
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    have hat := hcell c ha hb
    have hregion : ∀ u v, Rel u v → atomLabel a b c u = atomLabel a b c v := by
      intro u v huv
      obtain ⟨P, hP, hu⟩ := exists_mem_region (stateSurface h join) u
      refine hc P hP u hu v ?_
      obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hP
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hu).2⟩
      refine Finset.ext fun w => ?_
      simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw => .trans _ _ _ (.rel _ _ huv) hw,
        fun hw => .trans _ _ _ (.symm _ _ (.rel _ _ huv)) hw⟩
    let L : EndPoint D D' → Bool := Sum.elim
      (fun P => lab (inl (exists_liesOn B P).choose))
      fun P => lab (inr (exists_liesOn B' P).choose)
    have hlower : ∀ {x y : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool},
        stateCircle hD x = stateCircle hD y → lab (inl x) = lab (inl y) := fun {x y} e => by
      refine rel_of_stateCircle_eq (Setoid.ker fun x => lab (inl x)) (fun y => ?_) (fun m => rfl) e
      refine Setoid.ker_def.2 ((hat _).symm.trans (Eq.trans ?_ (hat _)))
      exact hregion _ _ (.inl ⟨(inl y.1, y.2), rfl, rfl⟩)
    have hupper : ∀ {x y : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool},
        stateCircle hD' x = stateCircle hD' y → lab (inr x) = lab (inr y) := fun {x y} e => by
      refine rel_of_stateCircle_eq (Setoid.ker fun x => lab (inr x)) (fun y => ?_) (fun m => rfl) e
      refine Setoid.ker_def.2 ((hat _).symm.trans (Eq.trans ?_ (hat _)))
      exact hregion _ _ (.inl ⟨(inr y.1, y.2), rfl, rfl⟩)
    have hL : ∀ {z x}, EndLiesOn B B' z x → L z = lab x := by
      rintro (P | P) (x | x) hx <;> simp only [EndLiesOn] at hx
      · exact hlower ((stateCircle_eq (exists_liesOn B P).choose_spec).trans
          (stateCircle_eq hx).symm)
      · exact hupper ((stateCircle_eq (exists_liesOn B' P).choose_spec).trans
          (stateCircle_eq hx).symm)
    have hle : circleJoins B B' S ≤ Setoid.ker L := by
      refine circleJoins_le ?_ fun P Q hPQ => ?_
      · rintro (P | P) (P' | P') hP <;> first | exact hP.elim | refine Setoid.ker_def.2 ?_
        · exact hlower ((stateCircle_eq (exists_liesOn B P).choose_spec).trans
            (((closedCircleOf_eq_iff hD P P').2 hP).trans
              (stateCircle_eq (exists_liesOn B P').choose_spec).symm))
        · exact hupper ((stateCircle_eq (exists_liesOn B' P).choose_spec).trans
            (((closedCircleOf_eq_iff hD' P P').2 hP).trans
              (stateCircle_eq (exists_liesOn B' P').choose_spec).symm))
      · obtain ⟨x, hx⟩ := exists_liesOn B P
        obtain ⟨y, hy⟩ := exists_liesOn B' Q
        refine Setoid.ker_def.2 ((hL (z := inl P) (x := inl x) hx).trans (Eq.trans ?_
          (hL (z := inr Q) (x := inr y) hy).symm))
        exact (hat _).symm.trans ((hregion _ _ (.inr ⟨inl P, inr Q, inl x, inr y,
          (hjoin _ _).2 ⟨P, Q, hPQ, rfl, rfl⟩, hx, hy, rfl, rfl⟩)).trans (hat _))
    have hend : ∀ x, ∃ z, EndLiesOn B B' z x := by
      rintro (x | x) <;> obtain ⟨P, hP⟩ := exists_point x
      exacts [⟨inl P, hP⟩, ⟨inr P, hP⟩]
    intro x y hxy
    obtain ⟨z, hz⟩ := hend x
    obtain ⟨z', hz'⟩ := hend y
    rw [cellCircle_eq hz, cellCircle_eq hz', ← circleJoins_iff_linkClass_eq, hclass] at hxy
    exact (hL hz).symm.trans ((hle hxy).trans (hL hz'))
  · intro hlab
    have hlink : ∀ {x y z z'}, EndLiesOn B B' z x → EndLiesOn B B' z' y →
        circleJoins B B' S z z' → lab x = lab y := fun hx hy hz => hlab _ _ (by
      rw [cellCircle_eq hx, cellCircle_eq hy, ← circleJoins_iff_linkClass_eq, hclass]
      exact hz)
    let mark : StateMark D B ⊕ StateMark D' B' → Bool :=
      Sum.elim (a ∘ inr) (b ∘ inr)
    have hmate : ∀ m, mark (mate m) = mark m := fun m => by
      have hside := fun w => sidePoint_liesOn (B := B) (B' := B') (w, true)
      have key : ∀ w,
          lab (Sum.map (fun n => inr (n, true)) (fun n => inr (n, true)) w) = mark w := by
        rintro (n | n) <;> rfl
      exact (key _).symm.trans ((hlink (hside _) (hside _) (hseam (m, true))).trans (key _))
    let c : PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B') → Bool :=
      fun z => mark z.1
    have hc : ∀ m, c (h.seamOf m) = mark m := fun m => by
      rcases (h.seamOf_eq_iff m (h.seamOf m)).1 rfl with e | e
      · exact congrArg mark e.symm
      · exact ((congrArg mark e).trans (hmate _)).symm
    have hat := hcell c (fun m => hc (inl m)) (fun m => hc (inr m))
    refine ⟨c, fun P hP u hu v hv => ?_, fun m => hc (inl m), fun m => hc (inr m)⟩
    obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hP
    refine Setoid.ker_def.1 (Setoid.eqvGen_le (s := Setoid.ker (atomLabel a b c)) ?_
      (eqvGen_of_linkPiece_eq ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)))
    rintro u v (⟨⟨m | m, s⟩, rfl, rfl⟩ | ⟨p, q, x, y, hpq, hp, hq, rfl, rfl⟩)
    · refine (hat (inl (inr (m, s)))).trans (Eq.trans ?_
        (hat (inl (inr (stateInterval (m, s))))).symm)
      exact hlink (z := inl (inl (markSlot D B m s)))
        (z' := inl (inl (markSlot D B (stateInterval (m, s)).1 (stateInterval (m, s)).2)))
        (liesOn_markSlot (m, s)) (liesOn_markSlot _) (circleJoins_of_sameCircle
          ((closedCircleOf_eq_iff hD _ _).1
            (closedCircleOf_eq_of_cutSetoid (cutSetoid_interval (m, s)))))
    · refine (hat (inr (inr (m, s)))).trans (Eq.trans ?_
        (hat (inr (inr (stateInterval (m, s))))).symm)
      exact hlink (z := inr (inl (markSlot D' B' m s)))
        (z' := inr (inl (markSlot D' B' (stateInterval (m, s)).1 (stateInterval (m, s)).2)))
        (liesOn_markSlot (m, s)) (liesOn_markSlot _) (circleJoins_of_sameCircle
          ((closedCircleOf_eq_iff hD' _ _).1
            (closedCircleOf_eq_of_cutSetoid (cutSetoid_interval (m, s)))))
    · obtain ⟨P, Q, hPQ, rfl, rfl⟩ := (hjoin p q).1 hpq
      exact (hat x).trans ((hlink hp hq (circleJoins_of_link hPQ)).trans (hat y).symm)

omit hjoin hclass hseam in
/-- A surface between states is spanned by its ends. -/
theorem spans_stateSurface : (stateSurface h join).Spans where
  nonempty P hP := by
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hP
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  eq_false c _ hm z := by
    have : h.seamOf z.1 = z := (h.seamOf_eq_iff _ _).2 (.inl rfl)
    exact this ▸ hm z.1

namespace IsFramedPair

open UnorientedVirtualTangleDiagram.Triangle

omit hjoin hclass hseam

variable {F : Frame} {π : Pair} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
  (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)

/-- A surface with seams at the corners along local strands is labelled as a link that joins the
same circles. -/
theorem isLabelledBy_iff {i : Fin 7} (hi : π = Pair.ofMove i) {μ : Mark → Mark}
    (hμ : F.IsMarkPairing π μ)
    (hstrand : ∀ m, F.IsMark π m →
      π.strand (F.markSide π m true) = π.strand (F.markSide π (μ m) true))
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hclass : circleJoins B B' R = circleJoins B B' (outerLink F v base G φ))
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' → Bool) :
    (stateSurface (hP.isSeamPairing_liftMate hμ) join).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' (B := B) (B' := B') c) =
          Cobordism.linkClass (circleLink hD hD' R) (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' := by
  refine isLabelledBy_stateSurface_iff _ (S := outerLink F v base G φ) (fun z z' => ?_) hclass
    (hP.circleJoins_sidePoint φ hi hμ hstrand) a b
  rw [hjoin]
  exact ⟨fun ⟨P, hP, hz, hz'⟩ => ⟨P, _, ⟨hP, rfl⟩, hz, hz'⟩,
    fun ⟨P, _, ⟨hP, hQ⟩, hz, hz'⟩ => ⟨P, hP, hz, hQ ▸ hz'⟩⟩

end IsFramedPair

end Canon.ClarkMorrisonWalker

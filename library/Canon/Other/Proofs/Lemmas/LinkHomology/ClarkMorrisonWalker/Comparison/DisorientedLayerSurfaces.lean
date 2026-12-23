import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.OrientedValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TriangleCover
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleMates

/-!
# Surfaces at a disoriented layer of a third move

Surfaces across a slide are coloured by colourings that agree at the points joined across. Two
capped surfaces with marks at one crossing, of true degrees four apart, have values in a fixed
ratio under any surface to a markless state. The correction of the inclusion at a straight
oriented state is not coloured when the colours below are the first ones.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.isColouredBy_of_isMinimalSeamSurface`;
* `ClarkMorrisonWalker.exists_values_stack_capped`;
* `ClarkMorrisonWalker.not_isColouredBy_toggle`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair IsOut)
open Triangle (ofThree)
open Sum DisorientedSurface

/-- The composite of surfaces is that of their stack. -/
theorem ofSurface_comp_ofSurface {R : Type} [CommRing R] {ω : Rˣ}
    {X Y Z : UndottedDisorientedCob R ω} {f : DisorientedSurface X.smoothing Y.smoothing}
    (hf : f.IsUndotted) {g : DisorientedSurface Y.smoothing Z.smoothing} (hg : g.IsUndotted) :
    UndottedDisorientedCob.ofSurface f hf ≫ UndottedDisorientedCob.ofSurface g hg =
      UndottedDisorientedCob.ofSurface (f.stack g) (hf.stack hg) :=
  Subtype.ext (DisorientedLocalCob.ofSurface_comp f g)

/-- The value of the class of a surface is that of the surface. -/
theorem homColour_ofSurface {X Y : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Y.smoothing.Mark]
    {f : DisorientedSurface X.smoothing Y.smoothing} (hf : f.IsUndotted)
    (x : X.smoothing.Circle → Bool) (y : Y.smoothing.Circle → Bool) :
    homColour x y (UndottedDisorientedCob.ofSurface f hf) = f.seamedColour x y :=
  localColour_ofSurface x y f

variable {D D' D'' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {B'' : Finset (Fin D''.numCrossings)}

/-- A saddle is spanned from below. -/
theorem spansFromBelow_saddle {C : Finset (Fin D.numCrossings)} :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C)
      (samePoint D)).SpansFromBelow :=
  spansFromBelow_stateSurface _ (fun x => ⟨inl x, x, ⟨_, rfl, rfl⟩, .refl _⟩)
    fun i => ⟨inr i, _, rfl, rfl⟩

/-- Inserting a crossing changes whether that crossing is disoriented, and no other. -/
theorem isDisorientedAt_insert_iff {c : Fin D.numCrossings} (hc : c ∉ B) (x : Fin D.numCrossings) :
    (IsDisorientedAt D B x ↔ IsDisorientedAt D (insert c B) x) ↔ x ≠ c := by
  by_cases h : x = c
  · subst h
    cases hp : D.isPositive x <;> simp [IsDisorientedAt, hp, hc]
  · simp [IsDisorientedAt, h]

/-- An edge is its sign times the saddle. -/
theorem edgeMap_eq_smul {R : Type} [CommRing R] {ω : Rˣ} {C : Finset (Fin D.numCrossings)}
    (h : IsEdge B C) : edgeMap ω D B C = (edgeSign D B C : R) •
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) :=
  if_pos h

/-- The sign of an edge is minus one to the number of disoriented crossings after the new one. -/
theorem edgeSign_insert_eq {c : Fin D.numCrossings} (hc : c ∉ B) :
    edgeSign D B (insert c B) =
      (-1) ^ (Finset.univ.filter fun x => c < x ∧ IsDisorientedAt D B x).card := by
  rw [edgeSign, laterDisoriented, show insert c B \ B = {c} from ?_, Finset.sum_singleton]
  ext x
  by_cases h : x = c <;> simp [h, hc]

/-- A surface on two capped surfaces of true degrees four apart, with marks at one crossing of
the middle, has values in the ratio of their signs times `-i`. -/
theorem exists_values_stack_capped [IsEmpty (StateMark D B)] [IsEmpty (StateMark D'' B'')]
    {f f' : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    {g : DisorientedSurface (disorientedSmoothing D' B') (disorientedSmoothing D'' B'')}
    (hf : f.IsUndotted) (hf' : f'.IsUndotted) (hg : g.IsUndotted)
    (hcap : f.IsCapped) (hcap' : f'.IsCapped)
    (hsp : f.SpansFromBelow) (hsp' : f'.SpansFromBelow) (hspg : g.SpansFromBelow)
    {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
    {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
    {cU : (disorientedSmoothing D'' B'').Circle ⊕ StateMark D'' B'' × Bool → Bool}
    {s s' : ℂ} {d : ℤ} (hw : f.HasWeight cS cT s d) (hw' : f'.HasWeight cS cT s' (d - 4))
    (hgc : g.IsColouredBy cT cU) {c : Fin D'.numCrossings} (hc : IsDisorientedAt D' B' c)
    (huniq : ∀ x, IsDisorientedAt D' B' x → x = c) :
    ∃ X : ℂ, X ≠ 0 ∧
      (f.stack g).seamedColour (fun x => cS (inl x)) (fun y => cU (inl y)) = s * X ∧
      (f'.stack g).seamedColour (fun x => cS (inl x)) (fun y => cU (inl y)) =
        s' * (-Complex.I * X) := by
  have : IsEmpty (disorientedSmoothing D B).Mark := ‹IsEmpty (StateMark D B)›
  have : IsEmpty (disorientedSmoothing D'' B'').Mark := ‹IsEmpty (StateMark D'' B'')›
  obtain ⟨t, e, ht⟩ := hgc.exists_hasWeight
  have hw₁ := hw.stack_capped hcap ht (hsp.stack hspg).spans hc huniq
  have hw₂ := hw'.stack_capped hcap' ht (hsp'.stack hspg).spans hc huniq
  obtain ⟨n, hn, hv⟩ := hw₁.seamedColour_eq (hf.stack hg) (hsp.stack hspg).spans
  obtain ⟨n', hn', hv'⟩ := hw₂.seamedColour_eq (hf'.stack hg) (hsp'.stack hspg).spans
  obtain rfl : n' = n - 1 := by omega
  refine ⟨t * fringeSign (cT (inr ((⟨c, hc⟩, true), true))) * Complex.I ^ n, ?_, ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ht.sign_ne_zero ?_) (zpow_ne_zero _ Complex.I_ne_zero)
    unfold fringeSign
    split <;> norm_num
  · refine hv.trans ?_
    ring
  · refine hv'.trans ?_
    rw [zpow_sub_one₀ Complex.I_ne_zero, Complex.inv_I]
    ring

/-- Colourings that agree at the points joined across a slide colour its local surfaces. -/
theorem IsFramedPair.isColouredBy_of_isMinimalSeamSurface
    {M : ReidemeisterThreeData D D'} {i : Fin 7}
    (hP : IsFramedPair D D' B B' M.threeFrame (Pair.ofMove i) M.corners₃ M.triangleBase
      M.slidCorners₃ M.slidBase (finCongr M.numCrossings_eq) M.slideEquiv)
    {k : PointColouring D} {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ P, IsJoinedPoint false M.threeFrame M.corners₃ M.triangleBase P →
      k' (Sum.map M.slideEquiv (finCongr M.numFreeCircles_eq) P) = k P)
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B B'
      f) :
    f.IsColouredBy (stateColour k B) (stateColour k' B') := by
  obtain ⟨μ, hμ, rfl, -, -, hkept⟩ := hP.exists_mate_of_isMinimalSeamSurface
    (finCongr M.numFreeCircles_eq) (M.slideOuter_iff hP) M.mem_corners_iff hf
  exact hP.isColouredBy _ hμ (fun m hm => (hkept m hm).colour_eq) hk hk' hkk (M.slideOuter_iff hP)

/-- The sign of a corner of the slid triangle. -/
theorem _root_.Canon.LinkHomology.ReidemeisterThreeData.isPositive_position
    (M : ReidemeisterThreeData D D') (k : Fin 3) :
    D'.isPositive (finCongr M.numCrossings_eq (M.corner k)) =
      D.isPositive (M.corner (Equiv.swap 0 1 k)) := by
  have h := M.isPositive_slidCorners₃ (Equiv.swap 0 1 k)
  rwa [M.slidCorners₃_apply, Equiv.swap_apply_self] at h

/-- With the layer of the isotopy disoriented, the two other corners have different signs. -/
theorem _root_.Canon.LinkHomology.ReidemeisterThreeData.isPositive_crossingB
    (M : ReidemeisterThreeData D D') (hc : D.isPositive M.crossingC = true) :
    D.isPositive M.crossingB = !D.isPositive M.crossingA := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hP := M.isFramedPair_slide (i := 6) (B := {M.crossingC}) (C := {M.crossingC}) rfl
    (by simp [ReidemeisterThreeData.cornerState, Pair.ofMove, hac, hbc])
    (by simp [ReidemeisterThreeData.slidCornerState, Pair.ofMove, hac, hbc])
    fun _ _ => Iff.rfl
  have key : ∀ F : Frame, F.IsDisoriented (Pair.ofMove 6) false 2 →
      (F.IsDisoriented (Pair.ofMove 6) false 1 ↔ ¬F.IsDisoriented (Pair.ofMove 6) false 0) := by
    decide +kernel
  have hd := fun k => (hP.lower.isDisorientedAt_iff k).symm
  have h2 : IsDisorientedAt D {M.crossingC} M.crossingC := by simp [IsDisorientedAt, hc]
  have h := key _ ((hd 2).2 h2)
  rw [hd, hd] at h
  change IsDisorientedAt D {M.crossingC} M.crossingB ↔
    ¬IsDisorientedAt D {M.crossingC} M.crossingA at h
  revert h
  cases ha : D.isPositive M.crossingA <;> cases hb : D.isPositive M.crossingB <;>
    simp [IsDisorientedAt, ha, hb, hac, hbc]

/-- The correction of a straight pair at a markless state has no colours above the first ones
below, as the two sides of a mark at the first corner are joined to the state before. -/
theorem IsFramedPair.not_isColouredBy_correction [IsEmpty (StateMark D B)]
    {A : Finset (Fin D.numCrossings)} {F : Frame} {v : Fin 3 ↪ Fin D.numCrossings}
    {base : Fin 3 → Fin 4}
    (hP : IsFramedPair D D B A F (Pair.ofMove 0) v base v base (Equiv.refl _) (Equiv.refl _))
    (hd : IsDisorientedAt D A (v 0)) {join : EndPoint D D → EndPoint D D → Prop}
    (hjoin : ∀ P, IsJoinedPoint false F v base P → join (inl P) (inr P))
    {mate : StateMark D B ⊕ StateMark D A → StateMark D B ⊕ StateMark D A}
    (hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D A) mate)
    (cT : (disorientedSmoothing D A).Circle ⊕ StateMark D A × Bool → Bool) :
    ¬(stateSurface hm join).IsColouredBy
      (Sum.elim (fun _ => false) fun m => isEmptyElim (α := StateMark D B) m.1) cT := by
  rintro ⟨c, hc, -, hcT⟩
  have hframe : F.IsDisoriented (Pair.ofMove 0) true 0 := (hP.upper.isDisorientedAt_iff 0).1 hd
  obtain ⟨t, hout⟩ := (by decide +kernel : ∀ F : Frame, F.IsDisoriented (Pair.ofMove 0) true 0 →
    ∃ t, ∀ b, IsOut (F.markSide (Pair.ofMove 0) (true, 0, t) b).2) _ hframe
  set n : StateMark D A := (⟨v 0, hd⟩, t)
  suffices ∀ b, cT (inr (n, b)) = false by
    have h₁ := (hcT n true).trans (this true)
    have h₂ := (hcT n false).trans (this false)
    change c _ = false at h₁
    change (!c _) = false at h₂
    rw [h₁] at h₂
    exact Bool.noConfusion h₂
  intro b
  have hq : join (inl (inl (markSlot D A n b))) (inr (inl (markSlot D A n b))) := by
    refine hjoin _ ?_
    rw [show markSlot D A n b = _ from hP.upper.markSlot_eq (k := 0) hd t b]
    exact IsFramedPair.isJoinedPoint_of_isOut (hout b)
  obtain ⟨a, ha⟩ := exists_liesOn B (inl (markSlot D A n b))
  rcases a with s | y
  swap
  · exact isEmptyElim (α := StateMark D B) y.1
  obtain ⟨P, hP, hu⟩ := exists_mem_region (stateSurface hm join)
    (endAtom B _ hm.seamOf (inl (inl s)))
  refine (hcT n b).symm.trans
    ((hc P hP _ ?_ _ hu).trans (rfl : Sum.elim (fun _ => false) _ (inl s) = false))
  obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hP
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hu).2⟩
  have e : Relation.EqvGen (fun u v => IntervalStep hm.seamOf u v ∨ ∃ p q x y,
      join p q ∧ EndLiesOn B A p x ∧ EndLiesOn B A q y ∧ endAtom B _ hm.seamOf x = u ∧
          endAtom B _ hm.seamOf y = v)
      (endAtom B _ hm.seamOf (inl (inl s))) (endAtom B _ hm.seamOf (inr (inr (n, b)))) :=
    .rel _ _ (.inr ⟨_, _, inl (inl s), inr (inr (n, b)), hq, ha, liesOn_markSlot _, rfl, rfl⟩)
  refine Finset.ext fun w => ?_
  simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => .trans _ _ _ e hw, fun hw => .trans _ _ _ (.symm _ _ e) hw⟩

/-- So is the correction of a third move, if the first corner is negative. -/
theorem not_isColouredBy_toggle {M : ReidemeisterThreeData D D'}
    {O : Finset (Fin D.numCrossings)} [IsEmpty (StateMark D O)]
    (hst : (ofThree M).IsStraight O) (hA : D.isPositive M.crossingA = false)
    {mate : StateMark D O ⊕ StateMark D ((ofThree M).toggle O) →
      StateMark D O ⊕ StateMark D ((ofThree M).toggle O)}
    (hm : IsSeamPairing (S := disorientedSmoothing D O)
      (T := disorientedSmoothing D ((ofThree M).toggle O)) mate)
    (cT : (disorientedSmoothing D ((ofThree M).toggle O)).Circle ⊕
      StateMark D ((ofThree M).toggle O) × Bool → Bool) :
    ¬(stateSurface hm (ofThree M).keepOuter).IsColouredBy
      (Sum.elim (fun _ => false) fun m => isEmptyElim (α := StateMark D O) m.1) cT := by
  refine (ReidemeisterThreeData.isFramedPair_of_isStraight hst).1.not_isColouredBy_correction ?_
    (fun P hP => ⟨_, (M.isOuterPoint_oldSides_iff _).2 hP, rfl, rfl⟩) hm cT
  have hb : M.crossingA ∉ (ofThree M).toggle O := by
    rw [three_toggle_eq M hst]
    simp [M.crossing_ne.1]
  show IsDisorientedAt D ((ofThree M).toggle O) M.crossingA
  simp [IsDisorientedAt, hA, hb]

end Canon.ClarkMorrisonWalker

end

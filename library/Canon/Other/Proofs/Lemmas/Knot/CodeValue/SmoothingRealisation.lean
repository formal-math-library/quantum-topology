import Canon.Other.Proofs.Lemmas.Knot.CodeValue.BypassCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.UnorientedSmoothing

/-!
# Coloured smoothings of coloured projections

The points of space are coloured and the two strands at a crossing of a projection have the
colour `k₀`. The links that realise the smoothings of the crossing, oriented, with one component
reversed or with a component turned, then keep the components of other colours and have codes
that are the coloured smoothings of the code.

## Main results

* `Canon.LinkDiagram.exists_isBypassCode_corner`
* `Canon.LinkDiagram.exists_isBypassCode_reversed`
* `Canon.LinkDiagram.exists_isBypassCode_turned`
-/

noncomputable section

open Set Function

namespace Canon

variable {κ : Type}

namespace Link

/-- Keeping components is transitive. -/
lemma KeepsColours.trans {L M N : Link} {χ : EuclideanSpace ℝ (Fin 3) → κ} {k₀ : κ}
    (hM : M.IsColouredBy χ) (h : L.KeepsColours M χ k₀) (h' : M.KeepsColours N χ k₀) :
    L.KeepsColours N χ k₀ := fun i hi => by
  obtain ⟨j, g, hg⟩ := h i hi
  obtain ⟨l, g', hg'⟩ := h' j (by rwa [← hM j (g.toFun 0), hg])
  exact ⟨l, g.trans g', fun t => (hg' _).trans (hg t)⟩

/-- A link that keeps the components of `L` of other colours than `k₀`, and has at no other
points another colour, is coloured by points and its components of other colours are those. -/
lemma KeepsColours.isColouredBy {L M : Link} {χ : EuclideanSpace ℝ (Fin 3) → κ} {k₀ : κ}
    (hL : L.IsColouredBy χ) (h : L.KeepsColours M χ k₀)
    (hM : ∀ j t, χ (M.curve j t) ≠ k₀ → ∃ i u, L.curve i u = M.curve j t) :
    M.IsColouredBy χ ∧ M.KeepsColours L χ k₀ := by
  have key : ∀ j t, χ (M.curve j t) ≠ k₀ →
      ∃ i, χ (L.curve i 0) ≠ k₀ ∧
        ∃ g : CircleReparam, ∀ u, M.curve j u = L.curve i (g.toFun u) := by
    intro j t ht
    obtain ⟨i, u, hu⟩ := hM j t ht
    have hi : χ (L.curve i 0) ≠ k₀ := by rwa [← hL i u, hu]
    obtain ⟨j', g, hg⟩ := h i hi
    obtain rfl : j' = j := (M.eq_imp _ _ _ _ ((hg u).trans hu)).1
    exact ⟨i, hi, g.symm, fun w =>
      (congrArg (M.curve j') (g.toFun_symm w)).symm.trans (hg _)⟩
  refine ⟨fun j t => ?_, fun j hj => ?_⟩
  · by_cases h0 : χ (M.curve j t) = k₀ ∧ χ (M.curve j 0) = k₀
    · rw [h0.1, h0.2]
    obtain ⟨i, -, g, hg⟩ : ∃ i, χ (L.curve i 0) ≠ k₀ ∧
        ∃ g : CircleReparam, ∀ u, M.curve j u = L.curve i (g.toFun u) := by
      rcases not_and_or.1 h0 with h1 | h1 <;> exact key _ _ h1
    rw [hg, hg, hL, hL i (g.toFun 0)]
  · obtain ⟨i, -, g, hg⟩ := key j 0 hj
    exact ⟨i, g, fun u => (hg u).symm⟩

/-- Reversing components of colour `k₀` keeps the others. -/
lemma keepsColours_reverseComponents (L : Link) (χ : EuclideanSpace ℝ (Fin 3) → κ) {k₀ : κ}
    {r : Fin L.numComponents → Bool} (hr : ∀ i, r i = true → χ (L.curve i 0) = k₀) :
    L.KeepsColours (L.reverseComponents r) χ k₀ := fun i hi =>
  ⟨i, CircleReparam.id, fun t => by
    show (if r i then L.curve i (-t) else L.curve i t) = L.curve i t
    rw [if_neg fun h => hi (hr i h)]⟩

/-- A crossing list renumbered. -/
lemma IsCrossingList.renumber {L : Link} {C C' : Type*} {P : C × Bool → Fin L.numComponents × ℝ}
    (hP : L.IsCrossingList P) (e : C' ≃ C) : L.IsCrossingList (P ∘ Prod.map e id) where
  shadow_eq c := hP.shadow_eq (e c)
  height_lt c := hP.height_lt (e c)
  eq_of_sameParam x y h :=
    (e.injective.prodMap Function.injective_id) (hP.eq_of_sameParam _ _ h)
  exists_of_meet p q h h' := by
    obtain ⟨c, hc⟩ := hP.exists_of_meet p q h h'
    exact ⟨e.symm c, by simpa using hc⟩

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The link of the corners at a crossing, with the visits of the smoothed code at the points of
the visits of the code. -/
theorem exists_smooth_points (hg : L.IsGeneric)
    {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    {Q : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hQ : D.IsVisitList L Q)
    (hQv : ∀ d o, L.curve (Q (d, o)).1 (Q (d, o)).2 =
      L.curve (v (d, xor o (D.isPositive d))).1 (v (d, xor o (D.isPositive d))).2)
    (c : Fin D.numCrossings) (K : Link.CornerData L fun b => Q (c, b)) :
    ∃ (M : Link) (w : Fin (D.smooth c).numCrossings × Bool → Fin M.numComponents × ℝ),
      (D.smooth c).IsProjectionVia M w ∧ M.IsGeneric ∧ K.IsSquareReplacement M K.corner ∧
      (∀ k, (∀ b, (Q (c, b)).1 ≠ k) →
        ∃ (i : Fin M.numComponents) (o : ℝ), ∀ t, M.curve i (o + t) = L.curve k t) ∧
      ∀ (d : {d // d ≠ c}) (o : Bool), M.curve (w (skipEquiv c d, o)).1 (w (skipEquiv c d, o)).2 =
        L.curve (v (d.1, o)).1 (v (d.1, o)).2 := by
  obtain ⟨M, hM, hR, -, -, htr, P, hV, hP⟩ := exists_smooth_of_visits hg hQ c K
  refine ⟨M, _, hV.isProjectionVia, hM.1, hR, htr, fun d o => ?_⟩
  have hu : D.unskip c (skipEquiv c d) = d.1 :=
    congrArg Subtype.val ((skipEquiv c).symm_apply_apply d)
  show M.curve (P (D.unskip c (skipEquiv c d),
    xor o (D.isPositive (D.unskip c (skipEquiv c d))))).1 _ = _
  simp only [Function.comp_apply, Prod.map, id, hu]
  rw [show (D.smooth c).isPositive (skipEquiv c d) = D.isPositive d.1 from congrArg _ hu,
    hP _ d.2, hQv, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

variable [D.Colouring κ] {χ : EuclideanSpace ℝ (Fin 3) → κ} {k₀ : κ}
  {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (c : Fin D.numCrossings)
  (hL : L.IsColouredBy χ)
  (hcol : ∀ x, D.colour x = χ (L.curve (v (x.1, isUpper x)).1 0))
  (hcirc : D.circleColours = (Link.unvisited v).val.map fun i => χ (L.curve i 0))
  (hc : ∀ o, χ (L.curve (v (c, o)).1 0) = k₀)

include hL hcol hcirc hc in
/-- The oriented smoothing of a crossing of strands of colour `k₀`, realised by corners of that
colour, is the coloured smoothing of the code. -/
theorem exists_isBypassCode_corner (hg : L.IsGeneric)
    {Q : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hQ : D.IsVisitList L Q)
    (hQv : ∀ d o, SameParam (Q (d, o)) (v (d, xor o (D.isPositive d))))
    (K : Link.CornerData L fun b => Q (c, b))
    (hcorner : ∀ o x, |x| ≤ K.radius → χ (K.corner o x) = k₀) :
    ∃ M : Link, M.IsColouredBy χ ∧ L.KeepsColours M χ k₀ ∧ M.KeepsColours L χ k₀ ∧
      K.IsSquareReplacement M K.corner ∧
      ∃ _ : (D.smooth c).Colouring κ,
        (D.smooth c).IsColouredProjection M (fun i => χ (M.curve i 0)) ∧
        IsBypassCode D (D.smooth c) k₀ c (!D.isPositive c) (skipEquiv c) fun _ => false := by
  obtain ⟨M, w, hw, hgM, hR, htr, hpt⟩ :=
    exists_smooth_points hg (v := v) hQ (fun d o => (L.curve_eq_of_sameParam (hQv d o)).symm) c K
  have hLM : L.KeepsColours M χ k₀ := fun k hk => by
    obtain ⟨i, o, hio⟩ := htr k fun o h =>
      hk (by rw [← h, (hQv c o).1]; exact hc _)
    exact ⟨i, ⟨fun t => o + t, contDiff_const.add contDiff_id, fun t => by simp,
      fun t => by ring⟩, hio⟩
  obtain ⟨hM, hML⟩ := hLM.isColouredBy hL fun j t ht => by
    rcases (hR.mem_iff _).1 ⟨j, t, rfl⟩ with ⟨h, -⟩ | ⟨o, x, hx, h⟩
    exacts [h, absurd (h ▸ hcorner o x hx) ht]
  refine ⟨M, hM, hLM, hML, hR, exists_isBypassCode hL hM hLM hML hcol hcirc hc ⟨hgM, w, hw⟩
    (hw.isCrossingList hgM) hw.followsOrder hw.2.2.2.2 (fun d => (hw.2.2.1 d).2.2) rfl hpt
    (fun x => ?_) (fun d => ?_) fun _ _ h => by simp at h⟩
  · have hs : ∀ y, movedSlot (E := D.smooth c) (skipEquiv c) (fun _ => false) y =
        D.slotsAway c y := fun y => Prod.ext rfl (add_zero _)
    rw [hs, hs]
    exact congrArg (fun z => D.slotsAway c (D.bypassPerm c _ z))
      ((D.slotsAway c).symm_apply_apply x)
  · simp only [Bool.xor_false]
    exact congrArg (fun z : {i // i ≠ c} => D.isPositive z.1) ((skipEquiv c).symm_apply_apply d)

include hL hcol hcirc hc in
/-- The smoothing against the orientation at a crossing of two components of colour `k₀`, realised
by corners of that colour after one of them is reversed, is the coloured smoothing of the code. -/
theorem exists_isBypassCode_reversed {D' : LinkDiagram}
    {E : Fin D.numCrossings ≃ Fin D'.numCrossings} {r : Fin L.numComponents → Bool}
    (hr : ∀ i, r i = true → χ (L.curve i 0) = k₀) (hgr : (L.reverseComponents r).IsGeneric)
    (hfree : D.numFreeCircles = D'.numFreeCircles)
    (hsign : ∀ d, D'.isPositive (E d) =
      (D.isPositive d ^^ (r (v (d, true)).1 ^^ r (v (d, false)).1)))
    (hedge : ∀ x, UnorientedDiagram.slotEquiv E (fun d => r (v (d, false)).1) (D.edge x) =
      D'.edge (UnorientedDiagram.slotEquiv E (fun d => r (v (d, false)).1) x))
    (hflip : D'.isPositive (E c) = !D.isPositive c)
    {Q : Fin D'.numCrossings × Bool → Fin (L.reverseComponents r).numComponents × ℝ}
    (hQ : D'.IsVisitList (L.reverseComponents r) Q)
    (hQv : ∀ d o, SameParam (Q (E d, o))
      (Link.reverseParam r (v (d, xor o (D'.isPositive (E d))))))
    (K : Link.CornerData (L.reverseComponents r) fun b => Q (E c, b))
    (hcorner : ∀ o x, |x| ≤ K.radius → χ (K.corner o x) = k₀) :
    ∃ M : Link, M.IsColouredBy χ ∧ L.KeepsColours M χ k₀ ∧ M.KeepsColours L χ k₀ ∧
      K.IsSquareReplacement M K.corner ∧
      ∃ (e : {d // d ≠ c} ≃ Fin (D'.smooth (E c)).numCrossings)
        (_ : (D'.smooth (E c)).Colouring κ),
        (D'.smooth (E c)).IsColouredProjection M (fun i => χ (M.curve i 0)) ∧
        IsBypassCode D (D'.smooth (E c)) k₀ c (D.isPositive c) e fun x => r (v x).1 := by
  set v' := fun x : Fin D'.numCrossings × Bool => Link.reverseParam r (v (E.symm x.1, x.2))
  obtain ⟨M, w, hw, hgM, hR, htr, hpt⟩ := exists_smooth_points hgr (v := v') hQ (fun d o => by
    obtain ⟨d, rfl⟩ := E.surjective d
    simpa [v'] using ((L.reverseComponents r).curve_eq_of_sameParam (hQv d o)).symm) (E c) K
  have hLM : L.KeepsColours M χ k₀ := fun k hk => by
    obtain ⟨i, o, hio⟩ := htr k fun o h =>
      hk (by rw [← h, (hQv c o).1]; exact hc _)
    refine ⟨i, ⟨fun t => o + t, contDiff_const.add contDiff_id, fun t => by simp,
      fun t => by ring⟩, fun t => (hio t).trans ?_⟩
    show (if r k then L.curve k (-t) else L.curve k t) = L.curve k t
    rw [if_neg fun h => hk (hr k h)]
  obtain ⟨hM, hML⟩ := hLM.isColouredBy hL fun j t ht => by
    rcases (hR.mem_iff _).1 ⟨j, t, rfl⟩ with ⟨⟨i, u, h⟩, -⟩ | ⟨o, x, hx, h⟩
    · refine ⟨i, if r i then -u else u, ?_⟩
      rw [← h]
      show _ = if r i then L.curve i (-u) else L.curve i u
      split_ifs <;> rfl
    · exact absurd (h ▸ hcorner o x hx) ht
  set e := (E.subtypeEquiv (q := (· ≠ E c)) fun _ => E.injective.ne_iff.symm).trans
    (skipEquiv (E c))
  have hfreeE : (D'.smooth (E c)).numFreeCircles =
      D.numFreeCircles + D.loopsAt c (D.isPositive c) := by
    show D'.numFreeCircles + D'.loopsAt (E c) (!D'.isPositive (E c)) = _
    rw [hflip, Bool.not_not, hfree, UnorientedDiagram.loopsAt_congr hedge]
  refine ⟨M, hM, hLM, hML, hR, e, exists_isBypassCode hL hM hLM hML hcol hcirc hc ⟨hgM, w, hw⟩
    (hw.isCrossingList hgM) hw.followsOrder hw.2.2.2.2 (fun d => (hw.2.2.1 d).2.2) hfreeE
    (fun d o => ?_) (fun x => ?_) (fun d => ?_) fun y _ h => hr _ h⟩
  · refine (hpt ⟨E d.1, E.injective.ne d.2⟩ o).trans ?_
    simp only [v', Equiv.symm_apply_apply, Link.curve_reverseParam]
  · have hs : ∀ y : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
        movedSlot (E := D'.smooth (E c)) e (fun z => r (v z).1) y = D'.slotsAway (E c)
          ⟨UnorientedDiagram.slotEquiv E (fun d => r (v (d, false)).1) y.1,
            E.injective.ne y.2⟩ := fun y => rfl
    rw [hs, hs]
    refine (congrArg (fun z => D'.slotsAway (E c) (D'.bypassPerm (E c) _ z))
      ((D'.slotsAway (E c)).symm_apply_apply _)).trans (congrArg _ (Subtype.ext ?_))
    show D'.bypass (E c) (!D'.isPositive (E c)) _ = _
    rw [hflip, Bool.not_not]
    exact (UnorientedDiagram.slotEquiv_bypass hedge c _ _).symm
  · exact (congrArg (fun z : {i // i ≠ E c} => D'.isPositive z.1)
      ((skipEquiv (E c)).symm_apply_apply _)).trans (hsign d.1)

include hL hcol hcirc hc in
/-- The smoothing against the orientation at a crossing of a component of colour `k₀` with itself,
realised by turned corners of that colour, is the coloured smoothing of the code. -/
theorem exists_isBypassCode_turned (hD : D.IsProjectionOf L) (hv : L.IsCrossingList v)
    (hvD : D.FollowsOrder v)
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i})
    (hs : ∀ d, (D.isPositive d = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (v (d, true)).1) (v (d, true)).2)
      (deriv (L.shadow (v (d, false)).1) (v (d, false)).2)))
    (hk : (v (c, true)).1 = (v (c, false)).1) (K : Link.CornerData L fun b => v (c, b))
    (hcorner : ∀ o x, |x| ≤ K.radius → χ (K.turnCorner o x) = k₀) :
    ∃ M : Link, M.IsColouredBy χ ∧ L.KeepsColours M χ k₀ ∧ M.KeepsColours L χ k₀ ∧
      K.IsSquareReplacement M K.turnCorner ∧
      ∃ (E : LinkDiagram) (e : {d // d ≠ c} ≃ Fin E.numCrossings) (_ : E.Colouring κ),
        E.IsColouredProjection M (fun i => χ (M.curve i 0)) ∧
        IsBypassCode D E k₀ c (D.isPositive c) e (turnBack v c) := by
  obtain ⟨E, e₂, P', hP', hE, hlist, horder, hsign, hfreeM, hfreeE, hturned⟩ :=
    hD.exists_isTurnedCode (e₁ := Equiv.refl _) hv hvD hfree hs c K hk
  have hR := K.isSquareReplacement_turnedLink hk hD.1
  set M := K.turnedLink hk hD.1
  have hLM : L.KeepsColours M χ k₀ := fun k hk' =>
    ⟨k, CircleReparam.id, fun t => by
      show K.turnedCurve k t = L.curve k t
      rw [Link.CornerData.turnedCurve, if_neg fun h => hk' (by rw [h]; exact hc true)]⟩
  obtain ⟨hM, hML⟩ := hLM.isColouredBy hL fun j t ht => by
    rcases (hR.mem_iff _).1 ⟨j, t, rfl⟩ with ⟨h, -⟩ | ⟨o, x, hx, h⟩
    exacts [h, absurd (h ▸ hcorner o x hx) ht]
  refine ⟨M, hM, hLM, hML, hR, E, _, exists_isBypassCode (M := M) hL hM hLM hML hcol hcirc hc hE
    (hlist.renumber e₂) horder
    (hfreeM.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      (e₂.surjective.prodMap surjective_id).forall)))
    hsign hfreeE (fun d o => ?_) (fun x => ?_) hturned.sign fun y _ h => ?_⟩
  · rw [Function.comp_apply, Prod.map]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, id, hP']
    exact K.turnedLink_curve hk hD.1 (K.isAway_crossing hk hv (c := c)
      (fun b => ⟨rfl, 0, by simp⟩) (x := (d.1, o)) d.2)
  · obtain ⟨Y, hY, hj⟩ := hturned.exists_joined x.1 x.2
    obtain ⟨h₁, h₂⟩ := hj x.2 hY
    rw [show D.bypassPerm c (D.isPositive c) x = ⟨Y, hY⟩ from Subtype.ext h₁]
    exact h₂
  · simp only [turnBack, decide_eq_true_eq] at h
    exact (congrArg (fun i => χ (L.curve i 0)) h.1).trans (hc true)

end LinkDiagram

end Canon

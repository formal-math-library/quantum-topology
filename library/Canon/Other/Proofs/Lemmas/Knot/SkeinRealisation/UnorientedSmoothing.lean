import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Switch
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.TurnedCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.TurnedLink
import Canon.Other.Proofs.Lemmas.Knot.SmoothingIso
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# Crossing changes and smoothings without orientation

A crossing of a diagram of a link may be switched or smoothed either way, and the diagram is
again one of a link. At a crossing of two components the smoothing against the orientation is
the oriented smoothing once one of them is reversed; at a crossing of a component with itself it
is the code of the link with that component turned.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- At a crossing of a component with itself the link with that component turned has a code of
the other crossings, at the turned parameters, in which the component is turned. -/
theorem IsProjectionOf.exists_isTurnedCode (hD : D.IsProjectionOf L) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e₁ : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e₁ id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e₁ c, true)).1) (P (e₁ c, true)).2)
      (deriv (L.shadow (P (e₁ c, false)).1) (P (e₁ c, false)).2)))
    (c : Fin D.numCrossings) (K : Link.CornerData L fun b => P (e₁ c, b))
    (hk : (P (e₁ c, true)).1 = (P (e₁ c, false)).1) :
    ∃ (E : LinkDiagram) (e₂ : Fin E.numCrossings ≃ {d : C // d ≠ e₁ c})
      (P' : {d : C // d ≠ e₁ c} × Bool → Fin L.numComponents × ℝ),
      (∀ x, P' x = Link.turnParam (fun b => P (e₁ c, b)) (P (x.1.1, x.2))) ∧
      E.IsProjectionOf (K.turnedLink hk hD.1) ∧ (K.turnedLink hk hD.1).IsCrossingList P' ∧
      E.FollowsOrder (P' ∘ Prod.map e₂ id) ∧
      (∀ d, (E.isPositive d = true ↔ 0 < Link.planeCross
        (deriv ((K.turnedLink hk hD.1).shadow (P' (e₂ d, true)).1) (P' (e₂ d, true)).2)
        (deriv ((K.turnedLink hk hD.1).shadow (P' (e₂ d, false)).1) (P' (e₂ d, false)).2))) ∧
      E.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P' x).1 ≠ i} ∧
      E.numFreeCircles = D.numFreeCircles + D.loopsAt c (D.isPositive c) ∧
      IsTurnedCode D E (P ∘ Prod.map e₁ id) c
        ((e₁.subtypeEquiv (q := (· ≠ e₁ c)) fun _ => e₁.injective.ne_iff.symm).trans e₂.symm) := by
  classical
  have hg := hD.1
  revert K
  set p : Bool → Fin L.numComponents × ℝ := fun b => P (e₁ c, b)
  intro K
  have hpc : ∀ b, SameParam (P (e₁ c, b)) (p b) := fun b => ⟨rfl, 0, by simp [p]⟩
  obtain ⟨E, hE⟩ := (K.isGeneric_turnedLink hk hg hP hpc).exists_isProjectionOf
  obtain ⟨e₂, hv', hfree', hs'⟩ := hE.exists_equiv (K.isCrossingList_turned hk hg hP hpc)
  set v := P ∘ Prod.map e₁ id with hvdef
  set e : {d // d ≠ c} ≃ Fin E.numCrossings :=
    (e₁.subtypeEquiv (q := (· ≠ e₁ c)) fun _ => e₁.injective.ne_iff.symm).trans e₂.symm with hedef
  -- the branches away from the crossing, as visits of the two codes
  have hpos : ∀ x : Fin D.numCrossings × Bool,
      turnVisit v c x = Link.turnParam p (v x) := fun x => by
    by_cases hx : (v x).1 = (p true).1
    · rw [turnVisit, Link.turnParam, if_pos hx, if_pos (show (v x).1 = (v (c, true)).1 from hx)]
      rfl
    · rw [turnVisit, Link.turnParam, if_neg hx, if_neg (show ¬(v x).1 = (v (c, true)).1 from hx)]
  have hback : ∀ x : Fin D.numCrossings × Bool,
      turnBack v c x = Link.CornerData.turnFactor p (v x) := fun x => by
    unfold turnBack Link.CornerData.turnFactor
    exact decide_eq_decide.2 Iff.rfl
  have hsame : ∀ z, (e.symm z).1 = e₁.symm (e₂ z).1 := fun z => rfl
  have hturned : IsTurnedCode D E v c e := by
    refine ⟨hv, hk.symm, ?_, fun d => ?_⟩
    · convert hv' using 1
      funext z
      show turnVisit v c _ = Link.turnParam p (P ((e₂ z.1).1, z.2))
      rw [hpos, hsame]
      simp [v]
    have hne := hP.planeCross_ne_zero hg (e₁ d.1)
    have haway : ∀ b, K.IsAway (v (d.1, b)) := fun b =>
      K.isAway_crossing hk hP hpc (x := (e₁ d.1, b)) fun h => d.2 (e₁.injective h)
    have h := hs' (e d)
    rw [show e₂ (e d) = ⟨e₁ d.1, fun h => d.2 (e₁.injective h)⟩ from e₂.apply_symm_apply _] at h
    erw [K.turnedLink_deriv hk hg (haway true), K.turnedLink_deriv hk hg (haway false),
      Link.planeCross_smul] at h
    rw [Bool.eq_iff_iff, h, hback, hback]
    have hsc := hs d.1
    simp only [v, Function.comp_apply, Prod.map, id]
    cases hp : D.isPositive d.1 <;>
      simp only [hp, Bool.false_eq_true, false_iff, true_iff] at hsc <;>
      rcases Bool.eq_false_or_eq_true (Link.CornerData.turnFactor p (P (e₁ d.1, true))) with
        h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (Link.CornerData.turnFactor p (P (e₁ d.1, false))) with
        h₂ | h₂ <;> simp only [p] at h₁ h₂ ⊢ <;>
      simp [h₁, h₂] <;> first | exact hsc | exact not_lt.1 hsc |
        exact (not_lt.1 hsc).lt_of_ne hne | exact hsc.le
  refine ⟨E, e₂, _, fun _ => rfl, hE, K.isCrossingList_turned hk hg hP hpc, hv', hs', hfree', ?_,
    hturned⟩
  have hS : {i | ∀ x : Fin D.numCrossings × Bool, (v x).1 ≠ i} =
      {i | ∀ x, (P x).1 ≠ i} := by
    ext i
    exact ⟨fun hi x => by simpa [v] using hi (e₁.symm x.1, x.2),
      fun hi x => hi (e₁ x.1, x.2)⟩
  have hcard : D.numFreeCircles =
      {i : Fin L.numComponents | ∀ x, (P x).1 ≠ i}.ncard :=
    hfree.trans (Nat.card_coe_set_eq {i : Fin L.numComponents | ∀ x, (P x).1 ≠ i})
  rw [hcard, ← hS, ← hturned.ncard_eq]
  refine hfree'.trans (Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    (Nat.card_coe_set_eq {i | ∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (v x).1 ≠ i}))
  refine ⟨fun hi x hx => ?_, fun hi x => ?_⟩
  · have := hi (⟨e₁ x.1, fun h => hx (e₁.injective h)⟩, x.2)
    rwa [Link.turnParam_fst] at this
  · rw [Link.turnParam_fst]
    have := hi (e₁.symm x.1.1, x.2) fun h => x.1.2 (by simp [← h])
    simpa [v] using this

/-- At a crossing of a component with itself the smoothing against the orientation is the code of
the link with that component turned, on any chart at the crossing. -/
theorem IsProjectionOf.exists_turnedLink_code (hD : D.IsProjectionOf L) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e₁ : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e₁ id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e₁ c, true)).1) (P (e₁ c, true)).2)
      (deriv (L.shadow (P (e₁ c, false)).1) (P (e₁ c, false)).2)))
    (c : Fin D.numCrossings) (K : Link.CornerData L fun b => P (e₁ c, b))
    (hk : (P (e₁ c, true)).1 = (P (e₁ c, false)).1) :
    ∃ E : LinkDiagram, E.IsProjectionOf (K.turnedLink hk hD.1) ∧
      E.toUnorientedDiagram.IsIso (D.toUnorientedDiagram.smooth c (D.isPositive c)) := by
  obtain ⟨E, e₂, P', -, hE, -, -, -, -, hfree', hturned⟩ :=
    hD.exists_isTurnedCode hP hv hfree hs c K hk
  exact ⟨E, hE, (hturned.isIso_smooth hfree').symm⟩

/-- At a crossing of a component with itself the smoothing against the orientation is a diagram
of the link with that component turned. -/
theorem IsProjectionOf.exists_smooth_turned (hD : D.IsProjectionOf L) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e₁ : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e₁ id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e₁ c, true)).1) (P (e₁ c, true)).2)
      (deriv (L.shadow (P (e₁ c, false)).1) (P (e₁ c, false)).2)))
    (c : Fin D.numCrossings) (hk : (P (e₁ c, true)).1 = (P (e₁ c, false)).1) :
    ∃ L' : Link, (D.toUnorientedDiagram.smooth c (D.isPositive c)).Represents L' := by
  have hne : ¬ SameParam (P (e₁ c, true)) (P (e₁ c, false)) := fun h => by
    simpa using hP.eq_of_sameParam _ _ h
  obtain ⟨K⟩ := hD.1.nonempty_cornerData (p := fun b => P (e₁ c, b)) hne (hP.shadow_eq (e₁ c))
  obtain ⟨E, hE, hiso⟩ := hD.exists_turnedLink_code hP hv hfree hs c K hk
  exact ⟨_, UnorientedDiagram.Represents.of_linkDiagram hE.represents hiso⟩

/-- Both smoothings of a crossing of a projection are diagrams of links. -/
theorem IsProjectionOf.exists_smooth_represents (hD : D.IsProjectionOf L)
    (c : Fin D.numCrossings) (b : Bool) :
    ∃ L' : Link, (D.toUnorientedDiagram.smooth c b).Represents L' := by
  rcases eq_or_ne b (!D.isPositive c) with rfl | hb
  · obtain ⟨L', hL'⟩ := hD.exists_smooth c
    exact ⟨L', UnorientedDiagram.Represents.of_linkDiagram hL'.represents
      (UnorientedDiagram.isIso_refl _)⟩
  obtain rfl : b = D.isPositive c := by revert hb; cases b <;> cases D.isPositive c <;> simp
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  obtain ⟨e₁, hv, hfree, hs⟩ := hD.exists_equiv hP
  by_cases hk : (P (e₁ c, true)).1 = (P (e₁ c, false)).1
  · exact hD.exists_smooth_turned hP hv hfree hs c hk
  obtain ⟨D', E, hD', hfree', hsign, hedge⟩ := hD.exists_reverseComponents_slotEquiv hP hv hfree hs
    fun i => decide (i = (P (e₁ c, false)).1)
  obtain ⟨L', hL'⟩ := hD'.exists_smooth (E c)
  have hpos : (!D'.isPositive (E c)) = D.isPositive c := by
    rw [hsign, decide_eq_false hk, decide_eq_true rfl]
    cases D.isPositive c <;> rfl
  exact ⟨L', UnorientedDiagram.Represents.of_linkDiagram hL'.represents
    (hpos ▸ (UnorientedDiagram.isIso_smooth hedge hfree' c _).symm)⟩

/-- Forgetting the orientation commutes with switching a crossing. -/
theorem toUnorientedDiagram_switchCrossing (D : LinkDiagram) (c : Fin D.numCrossings) :
    (D.switchCrossing c).toUnorientedDiagram.IsIso (D.toUnorientedDiagram.switchCrossing c) := by
  let r : Fin D.numCrossings → Bool := fun d => decide (d = c) && D.isPositive c
  let k : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  let k' : Fin D.numCrossings → Fin 4 := fun d => if d = c then 1 else 0
  let φ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
    (x.1, x.2 + if r x.1 then 2 else 0)
  have hk : ∀ x, D.rotateSlots k x = D.rotateSlots k' (φ x) := by
    rintro ⟨d, s⟩
    by_cases hd : d = c
    · subst hd
      cases h : D.isPositive d <;> simp [k, k', r, φ, UnorientedDiagram.rotateSlots, h] <;>
        (revert s; decide)
    · simp [k, k', r, φ, UnorientedDiagram.rotateSlots, hd]
  refine ⟨rfl, Equiv.refl _, r, fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  show φ ((D.rotateSlots k).symm (D.edge (D.rotateSlots k x))) =
    (D.rotateSlots k').symm (D.edge (D.rotateSlots k' (φ x)))
  rw [← hk, Equiv.eq_symm_apply, ← hk, Equiv.apply_symm_apply]

end LinkDiagram

namespace UnorientedDiagram

variable {D : UnorientedDiagram} {L : Link}

/-- A diagram of a link is, oriented, the projection of a link. -/
lemma Represents.exists_isProjectionOf (hD : D.Represents L) :
    ∃ (E : LinkDiagram) (L' : Link), E.IsProjectionOf L' ∧ E.toUnorientedDiagram.IsIso D := by
  obtain ⟨E, hE, r, L', -, hL'⟩ := hD
  exact ⟨E, L', hL', hE⟩

/-- Both smoothings of a crossing of a diagram of a link are diagrams of links. -/
theorem Represents.exists_smooth (hD : D.Represents L) (c : Fin D.numCrossings) (b : Bool) :
    ∃ L', (D.smooth c b).Represents L' := by
  obtain ⟨E, L₀, hE, hiso⟩ := hD.exists_isProjectionOf
  obtain ⟨c', hc', -⟩ := hiso.symm.exists_crossing c
  obtain ⟨L', hL'⟩ := hE.exists_smooth_represents c' b
  exact ⟨L', hL'.of_isIso (hc' b).symm⟩

/-- A crossing of a diagram of a link can be switched. -/
theorem Represents.exists_switchCrossing (hD : D.Represents L) (c : Fin D.numCrossings) :
    ∃ L', (D.switchCrossing c).Represents L' := by
  obtain ⟨E, L₀, hE, hiso⟩ := hD.exists_isProjectionOf
  obtain ⟨c', -, hc'⟩ := hiso.symm.exists_crossing c
  obtain ⟨L', hL'⟩ := hE.exists_switchCrossing c'
  exact ⟨L', Represents.of_linkDiagram hL'.represents
    ((E.toUnorientedDiagram_switchCrossing c').trans hc'.symm)⟩

end UnorientedDiagram

end Canon

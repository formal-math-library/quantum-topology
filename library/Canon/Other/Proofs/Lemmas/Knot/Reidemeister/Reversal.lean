import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reparam

/-!
# Codes of links with some components reversed

Reversing some components of a link in general position keeps it in general position, and its
code is the old one with the slots turned by a half-turn at the crossings where the lower strand
is reversed.
-/

noncomputable section

open Set

namespace Canon

namespace Link

variable {L : Link} (r : Fin L.numComponents → Bool)

/-- The parameter of a link with reversed components that corresponds to a parameter of `L`. -/
def reverseParam (p : Fin L.numComponents × ℝ) : Fin (L.reverseComponents r).numComponents × ℝ :=
  (p.1, if r p.1 then -p.2 else p.2)

lemma reverseParam_surjective : Function.Surjective (reverseParam r) := by
  intro p
  exact ⟨(p.1, if r p.1 then -p.2 else p.2), Prod.ext rfl (by
    dsimp only [reverseParam]
    split_ifs <;> simp)⟩

lemma sameParam_reverseParam (p q : Fin L.numComponents × ℝ) :
    SameParam (reverseParam r p) (reverseParam r q) ↔ SameParam p q := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  constructor <;> rintro ⟨rfl : i = j, k, hk⟩ <;> refine ⟨rfl, ?_⟩ <;>
    simp only [reverseParam] at hk ⊢ <;> cases hr : r i <;> simp [hr] at hk ⊢
  exacts [⟨k, hk⟩, ⟨-k, by push_cast; linarith⟩, ⟨k, hk⟩, ⟨-k, by push_cast; linarith⟩]

lemma curve_reverseParam (p : Fin L.numComponents × ℝ) :
    (L.reverseComponents r).curve (reverseParam r p).1 (reverseParam r p).2 = L.curve p.1 p.2 := by
  show (if r p.1 then L.curve p.1 (-(reverseParam r p).2) else _) = _
  dsimp only [reverseParam]
  cases r p.1 <;> simp

lemma shadow_reverseParam (p : Fin L.numComponents × ℝ) :
    (L.reverseComponents r).shadow (reverseParam r p).1 (reverseParam r p).2 =
      L.shadow p.1 p.2 := by
  simp only [shadow, curve_reverseParam]

lemma deriv_shadow_reverseParam (p : Fin L.numComponents × ℝ) :
    deriv ((L.reverseComponents r).shadow (reverseParam r p).1) (reverseParam r p).2 =
      (if r p.1 then (-1 : ℝ) else 1) • deriv (L.shadow p.1) p.2 := by
  cases hr : r p.1
  · have h : (L.reverseComponents r).shadow (reverseParam r p).1 = L.shadow p.1 :=
      funext fun t => by simp [shadow, reverseComponents, reverseParam, hr]
    rw [h]
    simp [reverseParam, hr]
  · have h : (L.reverseComponents r).shadow (reverseParam r p).1 = fun t => L.shadow p.1 (-t) :=
      funext fun t => by simp [shadow, reverseComponents, reverseParam, hr]
    rw [h, deriv_comp_neg]
    simp [reverseParam, hr]

/-- The crossings of a link with reversed components are those of the link. -/
lemma IsCrossingList.reverseComponents {C : Type*} {P : C × Bool → Fin L.numComponents × ℝ}
    (hP : L.IsCrossingList P) :
    (L.reverseComponents r).IsCrossingList fun x => reverseParam r (P x) where
  shadow_eq c := by simpa only [shadow_reverseParam] using hP.shadow_eq c
  height_lt c := by simpa only [curve_reverseParam] using hP.height_lt c
  eq_of_sameParam x y h := hP.eq_of_sameParam x y ((sameParam_reverseParam r _ _).1 h)
  exists_of_meet p q := by
    obtain ⟨p, rfl⟩ := reverseParam_surjective r p
    obtain ⟨q, rfl⟩ := reverseParam_surjective r q
    simp only [shadow_reverseParam, curve_reverseParam, sameParam_reverseParam]
    exact hP.exists_of_meet p q

/-- General position does not depend on the direction of any component. -/
theorem IsGeneric.reverseComponents (hL : L.IsGeneric) : (L.reverseComponents r).IsGeneric := by
  obtain ⟨C, _, P, hP⟩ := hL.exists_finite_crossingList
  refine (hP.reverseComponents r).isGeneric (fun i t => ?_) fun c => ?_
  · obtain ⟨p, hp⟩ := reverseParam_surjective r (i, t)
    have := deriv_shadow_reverseParam r p
    rw [hp] at this
    rw [this]
    exact smul_ne_zero (by split_ifs <;> norm_num) (hL.immersed _ _)
  · rw [deriv_shadow_reverseParam, deriv_shadow_reverseParam, planeCross_smul]
    exact mul_ne_zero (mul_ne_zero (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (hP.planeCross_ne_zero hL c)

end Link

lemma circleGap_neg_neg (a b : ℝ) : circleGap (-a) (-b) = circleGap b a := by
  rw [circleGap, circleGap, neg_sub_neg]

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- In a code that follows an order each visit is also the nearest one behind the next. -/
theorem FollowsOrder.circleGap_lt_behind {ι : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
    (hv : D.FollowsOrder v) {x y z : Fin D.numCrossings × Bool} (hy : (v y).1 = (v x).1)
    (hz : (v z).1 = (v x).1) (hne : z ≠ x)
    (hmin : ∀ w, (v w).1 = (v x).1 → circleGap (v x).2 (v y).2 ≤ circleGap (v x).2 (v w).2) :
    circleGap (v x).2 (v y).2 < circleGap (v z).2 (v y).2 := by
  have hzx : circleGap (v x).2 (v z).2 < 1 :=
    circleGap_lt_one fun h => hne (hv.1 x z hz.symm h).symm
  have hle := hmin z hz
  rcases eq_or_ne z y with rfl | hzy
  · simpa using hzx
  have hlt := hle.lt_of_ne fun h => hzy (hv.eq_of_circleGap_eq hy hz h).symm
  rw [circleGap_swap fun h => hzy (hv.1 y z (hy.trans hz.symm) h).symm, circleGap_sub hlt]
  linarith

/-- The code of a link with some components reversed: at each crossing the sign changes for
each of its branches that is reversed, and the slots make a half-turn when the lower one is. -/
theorem IsProjectionOf.exists_reverseComponents_crossingList (hD : D.IsProjectionOf L) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e₁ : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e₁ id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e₁ c, true)).1) (P (e₁ c, true)).2)
      (deriv (L.shadow (P (e₁ c, false)).1) (P (e₁ c, false)).2)))
    (r : Fin L.numComponents → Bool) :
    ∃ (D' : LinkDiagram) (E : Fin D.numCrossings ≃ Fin D'.numCrossings)
      (e₂ : Fin D'.numCrossings ≃ C),
      D'.IsProjectionOf (L.reverseComponents r) ∧ (∀ c, e₂ (E c) = e₁ c) ∧
      D'.FollowsOrder ((fun y => Link.reverseParam r (P y)) ∘ Prod.map e₂ id) ∧
      (∀ c, (D'.isPositive c = true ↔ 0 < Link.planeCross
        (deriv ((L.reverseComponents r).shadow (Link.reverseParam r (P (e₂ c, true))).1)
          (Link.reverseParam r (P (e₂ c, true))).2)
        (deriv ((L.reverseComponents r).shadow (Link.reverseParam r (P (e₂ c, false))).1)
          (Link.reverseParam r (P (e₂ c, false))).2))) ∧
      D.numFreeCircles = D'.numFreeCircles ∧
      (∀ c, D'.isPositive (E c) =
        (D.isPositive c ^^ (r (P (e₁ c, true)).1 ^^ r (P (e₁ c, false)).1))) ∧
      ∀ x, UnorientedDiagram.slotEquiv E (fun c => r (P (e₁ c, false)).1) (D.edge x) =
        D'.edge (UnorientedDiagram.slotEquiv E (fun c => r (P (e₁ c, false)).1) x) := by
  obtain ⟨D', hD'⟩ := (hD.1.reverseComponents r).exists_isProjectionOf
  obtain ⟨e₂, hv', hfree', hs'⟩ := hD'.exists_equiv (hP.reverseComponents r)
  set E := e₁.trans e₂.symm
  set v := P ∘ Prod.map e₁ id
  let ρ : Fin D.numCrossings × Bool → Bool := fun x => r (v x).1
  have hv'E : ∀ x, ((fun y => Link.reverseParam r (P y)) ∘ Prod.map e₂ id) (E x.1, x.2) =
      Link.reverseParam r (v x) := fun x => by simp [E, v, Prod.map]
  -- how the slots turn
  have hsign : ∀ c, D'.isPositive (E c) = (D.isPositive c ^^ (ρ (c, true) ^^ ρ (c, false))) := by
    intro c
    have hne := hP.planeCross_ne_zero hD.1 (e₁ c)
    have h := hs' (E c)
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply, Link.deriv_shadow_reverseParam] at h
    simp only [E, Equiv.trans_apply]
    rw [Bool.eq_iff_iff, h, Link.planeCross_smul]
    have hsc := hs c
    simp only [ρ, v, Function.comp_apply, Prod.map, id]
    cases hp : D.isPositive c <;> simp only [hp, Bool.false_eq_true, false_iff, true_iff] at hsc <;>
      cases r (P (e₁ c, true)).1 <;> cases r (P (e₁ c, false)).1 <;>
      simp <;> first | exact hsc | exact not_lt.1 hsc |
        exact (not_lt.1 hsc).lt_of_ne hne | exact hsc.le
  let ψ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := fun x =>
    (E x.1, x.2 + if ρ (x.1, false) then 2 else 0)
  have hout : ∀ c b, ψ (c, D.outSlot c b) =
      (E c, if ρ (c, b) then D'.inSlot (E c) b else D'.outSlot (E c) b) := by
    intro c b
    simp only [ψ, outSlot, inSlot, hsign]
    cases b <;> cases D.isPositive c <;> cases ρ (c, true) <;> cases ρ (c, false) <;> rfl
  have hin : ∀ c b, ψ (c, D.inSlot c b) =
      (E c, if ρ (c, b) then D'.outSlot (E c) b else D'.inSlot (E c) b) := by
    intro c b
    simp only [ψ, outSlot, inSlot, hsign]
    cases b <;> cases D.isPositive c <;> cases ρ (c, true) <;> cases ρ (c, false) <;> rfl
  -- edges go to edges
  have key : ∀ x : Fin D.numCrossings × Bool,
      ψ (D.edge (x.1, D.outSlot x.1 x.2)) = D'.edge (ψ (x.1, D.outSlot x.1 x.2)) := by
    intro x
    obtain ⟨y, hy, hyc, hmin⟩ := hv.2 x
    have hρ : ρ y = ρ x := congrArg r hyc
    rw [hy, hout, hin, hρ]
    have hcomp : ∀ z, (((fun y => Link.reverseParam r (P y)) ∘ Prod.map e₂ id) z).1 =
        (v x).1 → ∃ w, z = (E w.1, w.2) ∧ (v w).1 = (v x).1 := fun z hz =>
      ⟨(E.symm z.1, z.2), by simp, by
        have h := hv'E (E.symm z.1, z.2)
        simp only [Equiv.apply_symm_apply] at h
        exact (congrArg Prod.fst h).symm.trans hz⟩
    cases hρx : ρ x
    · refine (hv'.edge_eq (x := (E x.1, x.2)) (y := (E y.1, y.2)) ?_ fun z hz hne => ?_).symm
      · rw [hv'E, hv'E]
        exact hyc
      · obtain ⟨w, rfl, hw⟩ := hcomp z (hz.trans (by rw [hv'E]; rfl))
        have hρw : ρ w = false := (congrArg r hw).trans hρx
        rw [hv'E, hv'E, hv'E]
        simp only [Link.reverseParam, show r (v x).1 = false from hρx,
          show r (v y).1 = false from hρ.trans hρx, show r (v w).1 = false from hρw,
          Bool.false_eq_true, if_false]
        exact (hmin w hw).lt_of_ne fun h =>
          hne (by rw [hv.eq_of_circleGap_eq hyc hw h])
    · simp only [if_true]
      have h := hv'.edge_eq (x := (E y.1, y.2)) (y := (E x.1, x.2))
        (by rw [hv'E, hv'E]; exact hyc.symm) fun z hz hne => by
          obtain ⟨w, rfl, hw⟩ := hcomp z (hz.trans (by rw [hv'E]; exact hyc))
          rw [hv'E, hv'E, hv'E]
          simp only [Link.reverseParam, show r (v x).1 = true from hρx,
            show r (v y).1 = true from hρ.trans hρx,
            show r (v w).1 = true from (congrArg r hw).trans hρx, if_true, circleGap_neg_neg]
          exact hv.circleGap_lt_behind hyc hw (fun e => hne (by rw [e])) hmin
      rw [← h, D'.edge_edge]
  refine ⟨D', E, e₂, hD', fun c => e₂.apply_symm_apply _, hv', hs', ?_, hsign, fun x => ?_⟩
  · rw [hfree, hfree']
    rfl
  · show ψ (D.edge x) = D'.edge (ψ x)
    obtain ⟨z, rfl | rfl⟩ := exists_outgoing x
    · exact key z
    · rw [D.edge_edge, key, D'.edge_edge]

/-- The code of a link with some components reversed, without the lists of its crossings. -/
theorem IsProjectionOf.exists_reverseComponents_slotEquiv (hD : D.IsProjectionOf L) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e₁ : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e₁ id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e₁ c, true)).1) (P (e₁ c, true)).2)
      (deriv (L.shadow (P (e₁ c, false)).1) (P (e₁ c, false)).2)))
    (r : Fin L.numComponents → Bool) :
    ∃ (D' : LinkDiagram) (E : Fin D.numCrossings ≃ Fin D'.numCrossings),
      D'.IsProjectionOf (L.reverseComponents r) ∧ D.numFreeCircles = D'.numFreeCircles ∧
      (∀ c, D'.isPositive (E c) =
        (D.isPositive c ^^ (r (P (e₁ c, true)).1 ^^ r (P (e₁ c, false)).1))) ∧
      ∀ x, UnorientedDiagram.slotEquiv E (fun c => r (P (e₁ c, false)).1) (D.edge x) =
        D'.edge (UnorientedDiagram.slotEquiv E (fun c => r (P (e₁ c, false)).1) x) := by
  obtain ⟨D', E, -, hD', -, -, -, h⟩ :=
    hD.exists_reverseComponents_crossingList hP hv hfree hs r
  exact ⟨D', E, hD', h⟩

/-- Reversing some components of a link changes its code only by half-turns of the slots. -/
theorem IsProjectionOf.exists_reverseComponents (hD : D.IsProjectionOf L)
    (r : Fin L.numComponents → Bool) :
    ∃ D' : LinkDiagram, D'.toUnorientedDiagram.IsIso D.toUnorientedDiagram ∧
      D'.IsProjectionOf (L.reverseComponents r) := by
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  obtain ⟨e₁, hv, hfree, hs⟩ := hD.exists_equiv hP
  obtain ⟨D', E, hD', hfree', -, hedge⟩ :=
    hD.exists_reverseComponents_slotEquiv hP hv hfree hs r
  exact ⟨D', (UnorientedDiagram.isIso_iff.2 ⟨hfree', E, _, hedge⟩).symm, hD'⟩

end LinkDiagram

end Canon

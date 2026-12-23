import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Visits
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Knot.Diagram.Plane
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-!
# Lists of the crossings of a link

A link in general position whose crossings are listed by a finite type has a code, and every code
of it visits them in the order of their parameters.
-/

noncomputable section

namespace Canon

namespace Link

variable (L : Link) {C C' : Type*}

/-- `P` lists every crossing of the vertical projection once: `P (c, true)` and `P (c, false)`
are the parameters of the branches over and under at the crossing `c`. -/
structure IsCrossingList (P : C × Bool → Fin L.numComponents × ℝ) : Prop where
  shadow_eq : ∀ c, L.shadow (P (c, true)).1 (P (c, true)).2 =
    L.shadow (P (c, false)).1 (P (c, false)).2
  height_lt : ∀ c, L.curve (P (c, false)).1 (P (c, false)).2 2 <
    L.curve (P (c, true)).1 (P (c, true)).2 2
  eq_of_sameParam : ∀ x y, SameParam (P x) (P y) → x = y
  exists_of_meet : ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    L.curve q.1 q.2 2 < L.curve p.1 p.2 2 →
      ∃ c, SameParam (P (c, true)) p ∧ SameParam (P (c, false)) q

lemma sameParam_fract' (p : Fin L.numComponents × ℝ) : SameParam (p.1, Int.fract p.2) p :=
  ⟨rfl, ⌊p.2⌋, (Int.fract_add_floor p.2).symm⟩

lemma shadow_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.shadow q.1 q.2 = L.shadow p.1 p.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, shadow_add_int]

lemma curve_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    L.curve q.1 q.2 = L.curve p.1 p.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, curve_add_int]

lemma deriv_shadow_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q) :
    deriv (L.shadow q.1) q.2 = deriv (L.shadow p.1) p.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, deriv_shadow_add_int]

lemma eq_of_sameParam_of_mem {p q : Fin L.numComponents × ℝ} (hp : p.2 ∈ Set.Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Set.Ico (0 : ℝ) 1) (h : SameParam p q) : p = q := by
  obtain ⟨h₁, k, hk⟩ := h
  refine Prod.ext h₁ ?_
  rw [← Int.fract_eq_self.2 hp, ← Int.fract_eq_self.2 hq, hk, Int.fract_add_intCast]

variable {L}

/-- Distinct parameters over one point of the plane have different heights. -/
lemma height_ne {p q : Fin L.numComponents × ℝ} (h : L.shadow p.1 p.2 = L.shadow q.1 q.2)
    (hne : ¬ SameParam p q) : L.curve p.1 p.2 2 ≠ L.curve q.1 q.2 2 := fun hz => by
  refine hne (L.eq_imp _ _ _ _ ?_)
  simp only [shadow, Prod.mk.injEq] at h
  ext j
  fin_cases j
  exacts [h.1, h.2, hz]

/-- General position for parameters anywhere on the line. -/
lemma IsGeneric.sameParam_or (h : L.IsGeneric) {p q r : Fin L.numComponents × ℝ}
    (hq : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hr : L.shadow p.1 p.2 = L.shadow r.1 r.2) :
    SameParam p q ∨ SameParam p r ∨ SameParam q r := by
  have hs := L.sameParam_fract'
  have hm : ∀ t : ℝ, Int.fract t ∈ Set.Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h' := h.double (p.1, Int.fract p.2) (q.1, Int.fract q.2) (r.1, Int.fract r.2) (hm _) (hm _)
    (hm _) (by simpa only [← L.shadow_eq_of_sameParam (hs _)] using hq)
    (by simpa only [← L.shadow_eq_of_sameParam (hs _)] using hr)
  rcases h' with e | e | e
  · exact Or.inl ((hs p).symm.trans (e ▸ hs q))
  · exact Or.inr (Or.inl ((hs p).symm.trans (e ▸ hs r)))
  · exact Or.inr (Or.inr ((hs q).symm.trans (e ▸ hs r)))

namespace IsCrossingList

variable {P : C × Bool → Fin L.numComponents × ℝ} {Q : C' × Bool → Fin L.numComponents × ℝ}

/-- Two lists of the crossings of one link differ by a renaming. -/
theorem exists_equiv (hP : L.IsCrossingList P) (hQ : L.IsCrossingList Q) :
    ∃ e : C ≃ C', ∀ x, SameParam (P x) (Q (Prod.map e id x)) := by
  choose f hf using fun c => hQ.exists_of_meet _ _ (hP.shadow_eq c) (hP.height_lt c)
  have hbij : Function.Bijective f := by
    refine ⟨fun c d hcd => ?_, fun d => ?_⟩
    · exact congrArg Prod.fst (hP.eq_of_sameParam (c, true) (d, true)
        ((hf c).1.symm.trans (hcd ▸ (hf d).1)))
    · obtain ⟨c, hc, -⟩ := hP.exists_of_meet _ _ (hQ.shadow_eq d) (hQ.height_lt d)
      exact ⟨c, congrArg Prod.fst (hQ.eq_of_sameParam (f c, true) (d, true)
        ((hf c).1.trans hc))⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  rintro ⟨c, _ | _⟩
  exacts [(hf c).2.symm, (hf c).1.symm]

/-- An immersed shadow whose crossings are listed once each and are transversal is in general
position. -/
theorem isGeneric (hP : L.IsCrossingList P) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (htr : ∀ c, planeCross (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
      (deriv (L.shadow (P (c, false)).1) (P (c, false)).2) ≠ 0) : L.IsGeneric := by
  have hpart : ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      ¬ SameParam p q → ∃ c b, SameParam (P (c, b)) p ∧ SameParam (P (c, !b)) q := by
    intro p q h hne
    rcases lt_or_gt_of_ne (height_ne h hne) with hz | hz
    · obtain ⟨c, hc₁, hc₂⟩ := hP.exists_of_meet q p h.symm hz
      exact ⟨c, false, hc₂, hc₁⟩
    · obtain ⟨c, hc₁, hc₂⟩ := hP.exists_of_meet p q h hz
      exact ⟨c, true, hc₁, hc₂⟩
  refine ⟨himm, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨c, b, hcp, hcq⟩ := hpart p q hpq fun h =>
      hcon.1 (L.eq_of_sameParam_of_mem hp hq h)
    obtain ⟨d, b', hdp, hdr⟩ := hpart p r hpr fun h =>
      hcon.2.1 (L.eq_of_sameParam_of_mem hp hr h)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hP.eq_of_sameParam _ _ (hcp.trans hdp.symm))
    exact hcon.2.2 (L.eq_of_sameParam_of_mem hq hr (hcq.symm.trans hdr))
  · obtain ⟨c, b, hcp, hcq⟩ := hpart p q hpq fun h => hne (L.eq_of_sameParam_of_mem hp hq h)
    rw [L.deriv_shadow_eq_of_sameParam hcp, L.deriv_shadow_eq_of_sameParam hcq]
    cases b
    · exact fun h => htr c (by simp only [planeCross, Bool.not_false] at h ⊢; linarith)
    · exact htr c

end IsCrossingList

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link} {C : Type*}

/-- If a code visits the crossings of one list in the order of their parameters, with their
signs, then also those of every other list of the same crossings. -/
theorem exists_equiv_of_visits {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hv : D.FollowsOrder v) (hlist : L.IsCrossingList v)
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i})
    (hsign : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
      (deriv (L.shadow (v (c, false)).1) (v (c, false)).2)))
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) :
    ∃ e : Fin D.numCrossings ≃ C, D.FollowsOrder (P ∘ Prod.map e id) ∧
      D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i} ∧
      (∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (P (e c, true)).1) (P (e c, true)).2)
        (deriv (L.shadow (P (e c, false)).1) (P (e c, false)).2))) ∧
      ∀ x, SameParam (v x) (P (Prod.map e id x)) := by
  obtain ⟨e, he⟩ := hlist.exists_equiv hP
  refine ⟨e, ⟨fun x y h₁ ⟨k, hk⟩ => ?_, fun x => ?_⟩, ?_, fun c => ?_, he⟩
  · have := hP.eq_of_sameParam _ _ (SameParam.symm ⟨h₁.symm, k, hk⟩)
    exact (Equiv.prodCongr e (Equiv.refl Bool)).injective this
  · obtain ⟨y, hy, hyc, hmin⟩ := hv.2 x
    refine ⟨y, hy, (he y).1.symm.trans (hyc.trans (he x).1), fun z hz => ?_⟩
    obtain ⟨k, hk⟩ := (he x).2
    obtain ⟨l, hl⟩ := (he y).2
    obtain ⟨m, hm⟩ := (he z).2
    simp only [Function.comp_apply, hk, hl, hm, circleGap_add_int_left, circleGap_add_int_right]
    exact hmin z ((he z).1.trans (hz.trans (he x).1.symm))
  · rw [hfree]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun h x => by simpa [(he (e.symm x.1, x.2)).1] using h (e.symm x.1, x.2),
      fun h x => (he x).1 ▸ h (Prod.map e id x)⟩
  · have h₁ : SameParam (v (c, true)) (P (e c, true)) := he (c, true)
    have h₂ : SameParam (v (c, false)) (P (e c, false)) := he (c, false)
    rw [L.deriv_shadow_eq_of_sameParam h₁, L.deriv_shadow_eq_of_sameParam h₂]
    exact hsign c

/-- The visits by which a code is the projection of a link list its crossings. -/
theorem IsProjectionVia.isCrossingList {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hL : L.IsGeneric) (h : D.IsProjectionVia L v) : L.IsCrossingList v := by
  obtain ⟨hinj, hrange, hcross, -⟩ := h
  refine ⟨fun c => (hcross c).1, fun c => (hcross c).2.1,
    fun x y h => hinj (L.eq_of_sameParam_of_mem ((hrange _).1 ⟨x, rfl⟩).1
      ((hrange _).1 ⟨y, rfl⟩).1 h), fun p q hpq hz => ?_⟩
  have hne : ¬ SameParam p q := fun h => hz.ne (by rw [L.curve_eq_of_sameParam h])
  have hd : L.IsDoublePoint (p.1, Int.fract p.2) := L.isDoublePoint_of_eq
    (hpq.symm.trans (L.shadow_eq_of_sameParam (L.sameParam_fract' p)))
    fun h => hne ((L.sameParam_fract' p).symm.trans (SameParam.symm h))
  obtain ⟨⟨c, b⟩, hx⟩ := (hrange _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hd⟩
  have hp : SameParam (v (c, b)) p := hx ▸ L.sameParam_fract' p
  have hother : L.shadow (v (c, !b)).1 (v (c, !b)).2 = L.shadow p.1 p.2 := by
    rw [L.shadow_eq_of_sameParam hp]
    cases b
    exacts [(hcross c).1, (hcross c).1.symm]
  have hq : SameParam (v (c, !b)) q := by
    rcases hL.sameParam_or hother.symm hpq with h | h | h
    · exact absurd (hinj (L.eq_of_sameParam_of_mem ((hrange _).1 ⟨_, rfl⟩).1
        ((hrange _).1 ⟨_, rfl⟩).1 (hp.trans h))) (by simp)
    · exact absurd h hne
    · exact h
  cases b
  · exfalso
    rw [L.curve_eq_of_sameParam hp, L.curve_eq_of_sameParam hq] at hz
    exact lt_asymm hz (hcross c).2.1
  · exact ⟨c, hp, hq⟩

/-- The visits of a code of a link list its crossings in the order of their parameters, with
their signs. -/
theorem IsProjectionOf.exists_crossingList (hD : D.IsProjectionOf L) :
    ∃ v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ, L.IsCrossingList v ∧
      D.FollowsOrder v ∧
      D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i} ∧
      ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
        (deriv (L.shadow (v (c, false)).1) (v (c, false)).2)) := by
  obtain ⟨hL, v, hv⟩ := hD
  exact ⟨v, hv.isCrossingList hL, hv.followsOrder, hv.2.2.2.2, fun c => (hv.2.2.1 c).2.2⟩

/-- A code of a link visits the listed crossings in the order of their parameters, and its signs
are those of the crossings. -/
theorem IsProjectionOf.exists_equiv (hD : D.IsProjectionOf L)
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) :
    ∃ e : Fin D.numCrossings ≃ C, D.FollowsOrder (P ∘ Prod.map e id) ∧
      D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i} ∧
      ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
        (deriv (L.shadow (P (e c, true)).1) (P (e c, true)).2)
        (deriv (L.shadow (P (e c, false)).1) (P (e c, false)).2)) := by
  obtain ⟨v, hlist, hv, hfree, hsign⟩ := hD.exists_crossingList
  obtain ⟨e, he, hf, hs, -⟩ := exists_equiv_of_visits hv hlist hfree hsign hP
  exact ⟨e, he, hf, hs⟩

/-- Links whose crossings are listed with the same signs and in the same order have isomorphic
codes. -/
theorem isIso_of_crossingLists {D' : LinkDiagram} {L' : Link} (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (hm : L.numComponents = L'.numComponents)
    {P : C × Bool → Fin L.numComponents × ℝ} {P' : C × Bool → Fin L'.numComponents × ℝ}
    (hP : L.IsCrossingList P) (hP' : L'.IsCrossingList P')
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔ (P' x).1 = (P' y).1)
    (horder : ∀ x y z, (P y).1 = (P x).1 → (P z).1 = (P x).1 →
      circleGap (P x).2 (P y).2 < circleGap (P x).2 (P z).2 →
        circleGap (P' x).2 (P' y).2 < circleGap (P' x).2 (P' z).2)
    (hsign : ∀ c, (0 < Link.planeCross (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
        (deriv (L.shadow (P (c, false)).1) (P (c, false)).2) ↔
      0 < Link.planeCross (deriv (L'.shadow (P' (c, true)).1) (P' (c, true)).2)
        (deriv (L'.shadow (P' (c, false)).1) (P' (c, false)).2))) : D.IsIso D' := by
  obtain ⟨e, he, -, hs⟩ := hD.exists_equiv hP
  obtain ⟨e', he', -, hs'⟩ := hD'.exists_equiv hP'
  refine isIso_of_keepsOrder (e := e.trans e'.symm) he he' (fun c => ?_) ⟨?_, ?_⟩ ?_
  · rw [Bool.eq_iff_iff, hs', hs]
    simpa using (hsign (e c)).symm
  · intro x y
    simpa [Prod.map] using hcomp (e x.1, x.2) (e y.1, y.2)
  · intro x y z hy hz h
    simpa [Prod.map] using horder (e x.1, x.2) (e y.1, y.2) (e z.1, z.2) hy hz h
  · rw [hD.numComponents_eq, hD'.numComponents_eq, hm]

/-- The end of a visit by which the strand leaves, for `true`, or enters. -/
def slotOfVisit {n : ℕ} (p : Fin n → Bool) (x : (Fin n × Bool) × Bool) : Fin n × Fin 4 :=
  (x.1.1, if x.2 then (if x.1.2 then (if p x.1.1 then 1 else 3) else 2)
    else (if x.1.2 then (if p x.1.1 then 3 else 1) else 0))

lemma slotOfVisit_bijective {n : ℕ} (p : Fin n → Bool) :
    Function.Bijective (slotOfVisit p) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; ring⟩
  rintro ⟨⟨c, β⟩, o⟩ ⟨⟨c', β'⟩, o'⟩ h
  simp only [slotOfVisit, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [Prod.mk.injEq, true_and]
  generalize p c = q at h
  revert q β o β' o'
  decide

/-- A link in general position with finitely many crossings has a code. -/
theorem exists_isProjectionOf (hgen : L.IsGeneric) [Fintype C]
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) :
    ∃ D : LinkDiagram, D.IsProjectionOf L := by
  classical
  let e := (Fintype.equivFin C).symm
  let v : Fin (Fintype.card C) × Bool → Fin L.numComponents × ℝ := fun x =>
    ((P (e x.1, x.2)).1, Int.fract (P (e x.1, x.2)).2)
  have hv : ∀ x, SameParam (v x) (P (e x.1, x.2)) := fun x => L.sameParam_fract' _
  have hinj : ∀ x y, SameParam (v x) (v y) → x = y := fun x y h => by
    have := hP.eq_of_sameParam _ _ ((hv x).symm.trans (h.trans (hv y)))
    exact Prod.ext (e.injective (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  have hv' : Function.Injective v := fun x y h => hinj x y (h ▸ ⟨rfl, 0, by simp⟩)
  obtain ⟨s, hs⟩ := exists_equiv_next v fun x y h₁ hk => (hinj y x ⟨h₁.symm, hk⟩).symm
  let p : Fin (Fintype.card C) → Bool := fun c => decide (0 < Link.planeCross
    (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
    (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))
  let E := Equiv.ofBijective _ (slotOfVisit_bijective p)
  let g : (Fin (Fintype.card C) × Bool) × Bool → (Fin (Fintype.card C) × Bool) × Bool := fun x =>
    if x.2 then (s x.1, false) else (s.symm x.1, true)
  have hg : Function.Involutive g := by rintro ⟨x, _ | _⟩ <;> simp [g]
  have hgo : ∀ x, (g x).2 = !x.2 := by rintro ⟨x, _ | _⟩ <;> simp [g]
  have hout : ∀ x, ![false, p (E x).1, true, !p (E x).1] (E x).2 = x.2 := by
    rintro ⟨⟨c, β⟩, o⟩
    show ![false, p c, true, !p c] _ = o
    simp only [E, Equiv.ofBijective_apply, slotOfVisit]
    generalize p c = q
    revert q β o
    decide
  refine ⟨
    { numCrossings := Fintype.card C
      numFreeCircles := Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i}
      edge := (E.symm.trans hg.toPerm).trans E
      edge_edge := fun x => by simp [hg (E.symm x)]
      edge_ne := fun x hx => ?_
      isPositive := p
      edge_outgoing := fun x => ?_ }, hgen, v, hv', fun q => ?_, fun c => ?_, fun c b => ?_, rfl⟩
  · have := congrArg E.symm hx
    simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, Equiv.symm_apply_apply] at this
    simpa [hgo] using congrArg Prod.snd this
  · obtain ⟨y, rfl⟩ := E.surjective x
    simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, Equiv.symm_apply_apply, hout, hgo]
  · constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, L.isDoublePoint_of_eq
        (q := P (e x.1, !x.2)) ?_ fun h => ?_⟩
      · rw [← L.shadow_eq_of_sameParam (hv x)]
        cases x.2
        exacts [hP.shadow_eq _, (hP.shadow_eq _).symm]
      · simpa using congrArg Prod.snd (hP.eq_of_sameParam _ _ ((hv x).symm.trans (SameParam.symm h)))
    · rintro ⟨hq, r, -, hne, hsh⟩
      have hrq : ¬ SameParam r q := hne
      rcases lt_or_gt_of_ne (Link.height_ne hsh hrq) with hz | hz
      · obtain ⟨c, hc, -⟩ := hP.exists_of_meet q r hsh.symm hz
        exact ⟨(e.symm c, true), L.eq_of_sameParam_of_mem
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hq ((hv _).trans (by simpa using hc))⟩
      · obtain ⟨c, -, hc⟩ := hP.exists_of_meet r q hsh hz
        exact ⟨(e.symm c, false), L.eq_of_sameParam_of_mem
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hq ((hv _).trans (by simpa using hc))⟩
  · refine ⟨?_, ?_, by simp [p]⟩
    · rw [← L.shadow_eq_of_sameParam (hv _), ← L.shadow_eq_of_sameParam (hv _)]
      exact hP.shadow_eq _
    · rw [← L.curve_eq_of_sameParam (hv _), ← L.curve_eq_of_sameParam (hv _)]
      exact hP.height_lt _
  · refine ⟨(s (c, b)).1, (s (c, b)).2, ?_, (hs _).1, circleGap (v (c, b)).2 (v (s (c, b))).2,
      circleGap_pos _ _, circleGap_le_one _ _, exists_add_circleGap _ _, fun u hu hd => ?_⟩
    · show E (g (E.symm (E ((c, b), true)))) = E (s (c, b), false)
      simp [g]
    · obtain ⟨r, hr, hne, hsh⟩ := hd
      obtain ⟨z, hz⟩ : ∃ z, SameParam (v z) ((v (c, b)).1, u) := by
        rcases lt_or_gt_of_ne (Link.height_ne hsh (show ¬ SameParam r ((v (c, b)).1, u) from hne))
          with hz | hz
        · obtain ⟨d, hd, -⟩ := hP.exists_of_meet _ _ hsh.symm hz
          exact ⟨(e.symm d, true), (hv _).trans (by simpa using hd)⟩
        · obtain ⟨d, -, hd⟩ := hP.exists_of_meet _ _ hsh hz
          exact ⟨(e.symm d, false), (hv _).trans (by simpa using hd)⟩
      obtain ⟨hz₁, k, hk⟩ := hz
      have hgap : circleGap (v (c, b)).2 (v z).2 = u - (v (c, b)).2 :=
        circleGap_eq (by linarith [hu.1])
          (by linarith [hu.2, circleGap_le_one (v (c, b)).2 (v (s (c, b))).2])
          ⟨k, by simp only at hk; linarith⟩
      have := (hs (c, b)).2 z hz₁
      rw [hgap] at this
      linarith [hu.2]

end LinkDiagram

end Canon

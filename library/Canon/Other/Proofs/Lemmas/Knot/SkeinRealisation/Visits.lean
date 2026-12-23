import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram

/-!
# The visits of a projection

A code of a link is the same as a list of the double points by crossing and branch, with the
successor given by the order along the components. A successor that is nearest forwards stays so
after some of the visits are left out.
-/

noncomputable section

open Set Function

namespace Canon

section Nearest

open SkeinState

variable {X : Type*} {m : ℕ} {τ : Equiv.Perm (X × Bool)} {M : X × Bool → Fin m × ℝ}
  (hnext : ∀ w, (M (τ w)).1 = (M w).1 ∧ ∀ z, (M z).1 = (M w).1 →
    circleGap (M w).2 (M (τ w)).2 ≤ circleGap (M w).2 (M z).2)
  (hM : ∀ x y, SameParam (M x) (M y) → x = y)

include hnext hM in
/-- The end of a path through visits outside `S` is, from the visit before the path, no further
forwards than any visit in `S`. -/
lemma nearest_of_isPath {S : Set (X × Bool)} {l : List (X × Bool)} {w u z : X × Bool}
    (hl : IsPath τ (τ w) l u) (hS : ∀ a ∈ l, a ∉ S) :
    (M u).1 = (M w).1 ∧ (z ∈ S → (M z).1 = (M w).1 →
      circleGap (M w).2 (M u).2 ≤ circleGap (M w).2 (M z).2) := by
  induction l generalizing w with
  | nil =>
    obtain rfl : τ w = u := hl
    exact ⟨(hnext w).1, fun _ hz => (hnext w).2 z hz⟩
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨h₁, h₂⟩ := ih hl fun a ha => hS a (List.mem_cons_of_mem _ ha)
    refine ⟨h₁.trans (hnext w).1, fun hzS hz => ?_⟩
    rcases ((hnext w).2 z hz).eq_or_lt with h | h
    · obtain ⟨k, hk⟩ := exists_eq_add_of_circleGap_eq h.symm
      have := hM (τ w) z ⟨(hnext w).1.trans hz.symm, k, hk⟩
      exact absurd (this ▸ hzS) (hS _ (List.mem_cons_self ..))
    · have hle := h₂ hzS (hz.trans (hnext w).1.symm)
      rw [circleGap_sub h] at hle
      rw [circleGap_add (a := (M w).2) (b := (M (τ w)).2) (c := (M u).2)]
      · linarith
      · linarith [circleGap_le_one (M w).2 (M z).2]

include hnext hM in
/-- A set of visits that the successor keeps to itself holds all visits on the circles of its
members. -/
lemma mem_of_forall_apply_mem [Finite X] {b : Set (X × Bool)} (hb : ∀ x ∈ b, τ x ∈ b)
    {a z : X × Bool} (ha : a ∈ b) (hz : (M z).1 = (M a).1) : z ∈ b := by
  classical
  obtain ⟨x, ⟨hxb, hxz⟩, hmin⟩ := ({x ∈ b | (M z).1 = (M x).1} : Set (X × Bool)).exists_min_image
    (fun x => circleGap (M x).2 (M z).2) (Set.toFinite _) ⟨a, ha, hz⟩
  obtain ⟨h₁, h₂⟩ := hnext x
  rcases (h₂ z hxz).eq_or_lt with h | h
  · obtain ⟨k, hk⟩ := exists_eq_add_of_circleGap_eq h.symm
    rw [← hM (τ x) z ⟨h₁.trans hxz.symm, k, hk⟩]
    exact hb x hxb
  · have := hmin (τ x) ⟨hb x hxb, hxz.trans h₁.symm⟩
    rw [circleGap_sub h] at this
    linarith [circleGap_pos (M x).2 (M (τ x)).2]

end Nearest

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- A list of the visits of a code at the parameters of its strands: every double point is one
of them, the upper one is higher, the visit `(c, false)` runs east when the other runs north, and
the successor is the next one forwards along the component. -/
structure IsVisitList (D : LinkDiagram) (L : Link)
    (P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ) : Prop where
  injective : Injective P
  mem_range : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p
  partner : ∀ w : Fin D.numCrossings × Bool,
    L.shadow (P w).1 (P w).2 = L.shadow (P (w.1, !w.2)).1 (P (w.1, !w.2)).2
  upper_lt : ∀ c, L.curve (P (c, !D.upperVisit c)).1 (P (c, !D.upperVisit c)).2 2 <
    L.curve (P (c, D.upperVisit c)).1 (P (c, D.upperVisit c)).2 2
  sign : ∀ c, 0 < Link.planeCross (deriv (L.shadow (P (c, false)).1) (P (c, false)).2)
    (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
  free : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ w, (P w).1 ≠ i}
  next_nearest : ∀ w, (P (D.visitPerm w)).1 = (P w).1 ∧ ∀ z, (P z).1 = (P w).1 →
    circleGap (P w).2 (P (D.visitPerm w)).2 ≤ circleGap (P w).2 (P z).2

/-- Visits in the order of the parameters, numbered by upper and lower branch, are numbered by
east and north branch on exchanging the two at the positive crossings. -/
theorem isVisitList_of_followsOrder (hg : L.IsGeneric)
    {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hv : D.FollowsOrder v)
    (hinj : Injective v)
    (hrange : ∀ p, p ∈ range v ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i})
    (hcross : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.curve (v (c, false)).1 (v (c, false)).2 2 < L.curve (v (c, true)).1 (v (c, true)).2 2 ∧
      (D.isPositive c = true ↔ 0 <
        Link.planeCross (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
          (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))) :
    D.IsVisitList L fun w => v (w.1, xor w.2 (D.isPositive w.1)) := by
  let σ : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool := fun w =>
    (w.1, xor w.2 (D.isPositive w.1))
  have hσ : Involutive σ := fun w => by simp [σ]
  show D.IsVisitList L (v ∘ σ)
  refine ⟨hinj.comp hσ.injective, fun p => ?_, fun w => ?_, fun c => ?_, fun c => ?_,
    hfree.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => hσ.surjective.forall)),
    fun w => ?_⟩
  · rw [hσ.surjective.range_comp]
    exact hrange p
  · obtain ⟨c, b⟩ := w
    cases b <;> cases hc : D.isPositive c <;> simp [σ, hc, (hcross c).1]
  · cases hc : D.isPositive c <;> simp [σ, upperVisit, hc, (hcross c).2.1]
  · have h₁ := (hcross c).2.2
    cases hc : D.isPositive c <;>
      simp only [hc, Bool.false_eq_true, false_iff, true_iff, not_lt] at h₁
    · have hne := hg.transverse (v (c, true)) (v (c, false)) ((hrange _).1 ⟨_, rfl⟩).1
        ((hrange _).1 ⟨_, rfl⟩).1 (hinj.ne (by simp)) (hcross c).1
      simp only [Function.comp_apply, σ, hc, Bool.xor_false]
      rw [show ∀ u w : ℝ × ℝ, Link.planeCross w u = -Link.planeCross u w from
        fun u w => by simp [Link.planeCross]; ring, neg_pos]
      exact lt_of_le_of_ne h₁ hne
    · simpa [σ, hc] using h₁
  · obtain ⟨y, hy, hyc, hmin⟩ := hv.2 (σ w)
    have hy' : σ (D.visitPerm w) = y := by
      have h₁ : D.visitIn (D.visitPerm w) = D.visitIn (σ y) := by
        rw [visitIn_visitPerm]
        refine (show D.edge (D.visitOut w) = _ from hy).trans ?_
        simp [visitIn, σ]
      have h₂ := congrArg D.slotVisit h₁
      rw [slotVisit_visitIn, slotVisit_visitIn] at h₂
      rw [h₂, hσ]
    simp only [Function.comp_apply, hy']
    exact ⟨hyc, fun z hz => hmin (σ z) hz⟩

/-- A code of a link has a list of its visits. -/
theorem IsProjectionOf.exists_visits (hD : D.IsProjectionOf L) :
    ∃ P, D.IsVisitList L P := by
  obtain ⟨v, hv, hinj, hrange, hfree, hcross⟩ := hD.exists_followsOrder
  exact ⟨_, isVisitList_of_followsOrder hD.1 hv hinj hrange hfree hcross⟩

/-- A crossing list in the order and with the signs of a code gives a list of the visits of the
code at the same parameters up to turns. -/
theorem exists_isVisitList (hg : L.IsGeneric) {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P)
    {e : Fin D.numCrossings ≃ C} (hv : D.FollowsOrder (P ∘ Prod.map e id))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (P x).1 ≠ i})
    (hs : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (P (e c, true)).1) (P (e c, true)).2)
      (deriv (L.shadow (P (e c, false)).1) (P (e c, false)).2))) :
    ∃ Q, D.IsVisitList L Q ∧
      ∀ c b, SameParam (Q (c, b)) (P (e c, xor b (D.isPositive c))) := by
  let v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ := fun x =>
    ((P (e x.1, x.2)).1, Int.fract (P (e x.1, x.2)).2)
  have hvP : ∀ x, SameParam (v x) (P (e x.1, x.2)) := fun x => L.sameParam_fract' _
  have hinj : ∀ x y : Fin D.numCrossings × Bool,
      SameParam (P (e x.1, x.2)) (P (e y.1, y.2)) → x = y := fun x y h => by
    have := Prod.ext_iff.1 (hP.eq_of_sameParam _ _ h)
    exact Prod.ext (e.injective this.1) this.2
  have hmem : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hgap : ∀ x y, circleGap (v x).2 (v y).2 =
      circleGap (P (e x.1, x.2)).2 (P (e y.1, y.2)).2 := fun x y => by
    obtain ⟨-, k, hk⟩ := hvP x
    obtain ⟨-, l, hl⟩ := hvP y
    rw [hk, hl, circleGap_add_int_left, circleGap_add_int_right]
  have hvord : D.FollowsOrder v := by
    refine ⟨fun x y h₁ ⟨k, hk⟩ => hinj x y ((hvP x).symm.trans (SameParam.trans ?_ (hvP y))),
      fun x => ?_⟩
    · exact ⟨h₁, -k, by push_cast; linarith⟩
    · obtain ⟨y, hy, hyc, hmin⟩ := hv.2 x
      refine ⟨y, hy, hyc, fun z hz => ?_⟩
      rw [hgap, hgap]
      exact hmin z hz
  refine ⟨_, isVisitList_of_followsOrder hg hvord
    (fun x y h => hinj x y ((hvP x).symm.trans (h ▸ hvP y))) (fun p => ⟨?_, ?_⟩) ?_
    (fun c => ?_), fun c b => hvP (c, xor b (D.isPositive c))⟩
  · rintro ⟨x, rfl⟩
    have hshadow : ∀ b, L.shadow (P (e x.1, b)).1 (P (e x.1, b)).2 =
        L.shadow (P (e x.1, !b)).1 (P (e x.1, !b)).2 := by
      rintro (_ | _)
      exacts [(hP.shadow_eq _).symm, hP.shadow_eq _]
    refine ⟨hmem x, L.isDoublePoint_of_eq (q := P (e x.1, !x.2)) ?_ fun h => ?_⟩
    · rw [← hshadow, L.shadow_eq_of_sameParam (hvP x)]
    · have := Prod.ext_iff.1 (hP.eq_of_sameParam _ _ ((show SameParam (P (e x.1, !x.2)) (v x)
        from h).trans (hvP x)))
      exact Bool.not_ne_self x.2 this.2
  · rintro ⟨hp, q, hq, hne, hsh⟩
    have hne' : ¬ SameParam q p := hne
    rcases lt_or_gt_of_ne (Link.height_ne hsh hne') with h | h
    · obtain ⟨c, h₁, -⟩ := hP.exists_of_meet p q hsh.symm h
      exact ⟨(e.symm c, true), L.eq_of_sameParam_of_mem (hmem _) hp
        ((hvP _).trans (by simpa using h₁))⟩
    · obtain ⟨c, -, h₁⟩ := hP.exists_of_meet q p hsh h
      exact ⟨(e.symm c, false), L.eq_of_sameParam_of_mem (hmem _) hp
        ((hvP _).trans (by simpa using h₁))⟩
  · rw [hfree]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun h x => h (e x.1, x.2), fun h x => by simpa [v] using h (e.symm x.1, x.2)⟩
  · rw [← L.shadow_eq_of_sameParam (hvP (c, true)), ← L.shadow_eq_of_sameParam (hvP (c, false)),
      ← L.curve_eq_of_sameParam (hvP (c, true)), ← L.curve_eq_of_sameParam (hvP (c, false)),
      ← L.deriv_shadow_eq_of_sameParam (hvP (c, true)),
      ← L.deriv_shadow_eq_of_sameParam (hvP (c, false))]
    exact ⟨hP.shadow_eq _, hP.height_lt _, hs c⟩

/-- A list of the double points by crossing and branch, with the upper branch higher, the signs
of the code and the successor nearest forwards, shows the code as the projection of the link at
these points, the upper branch first. -/
theorem isProjectionVia_of_visits
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hinj : Injective P)
    (hrange : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hpartner : ∀ c, L.shadow (P (c, false)).1 (P (c, false)).2 =
      L.shadow (P (c, true)).1 (P (c, true)).2)
    (hupper : ∀ c, L.curve (P (c, !D.upperVisit c)).1 (P (c, !D.upperVisit c)).2 2 <
      L.curve (P (c, D.upperVisit c)).1 (P (c, D.upperVisit c)).2 2)
    (hsign : ∀ c, 0 < Link.planeCross (deriv (L.shadow (P (c, false)).1) (P (c, false)).2)
      (deriv (L.shadow (P (c, true)).1) (P (c, true)).2))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ w, (P w).1 ≠ i})
    (hnext : ∀ w, (P (D.visitPerm w)).1 = (P w).1 ∧ ∀ z, (P z).1 = (P w).1 →
      circleGap (P w).2 (P (D.visitPerm w)).2 ≤ circleGap (P w).2 (P z).2) :
    D.IsProjectionVia L fun w => P (w.1, xor w.2 (D.isPositive w.1)) := by
  let σ : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool := fun w =>
    (w.1, xor w.2 (D.isPositive w.1))
  have hσ : Involutive σ := fun w => by simp [σ]
  show D.IsProjectionVia L (P ∘ σ)
  refine ⟨hinj.comp hσ.injective, fun p => ?_, fun c => ?_, fun c o => ?_,
    hfree.trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => hσ.surjective.forall))⟩
  · rw [hσ.surjective.range_comp]
    exact hrange p
  · have hp := hpartner c
    have hu := hupper c
    have hs := hsign c
    cases hc : D.isPositive c <;> simp [σ, upperVisit, hc] at hp hu hs ⊢
    · refine ⟨hp.symm, hu, ?_⟩
      simp only [Link.planeCross] at hs ⊢
      linarith
    · exact ⟨hp, hu, hs⟩
  · obtain ⟨h₁, h₂⟩ := hnext (σ (c, o))
    refine ⟨(D.visitPerm (σ (c, o))).1, (σ (D.visitPerm (σ (c, o)))).2, ?_, ?_,
      circleGap (P (σ (c, o))).2 (P (D.visitPerm (σ (c, o)))).2, circleGap_pos _ _,
      circleGap_le_one _ _, ?_, fun u hu hd => ?_⟩
    · have he := D.visitIn_visitPerm (σ (c, o))
      simp only [visitIn, visitOut, σ, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at he
      exact he.symm
    · simpa [σ] using h₁
    · obtain ⟨k, hk⟩ := exists_add_circleGap (P (σ (c, o))).2 (P (D.visitPerm (σ (c, o)))).2
      exact ⟨k, by simpa [σ] using hk⟩
    · obtain ⟨z, hz⟩ := (hrange ((P (σ (c, o))).1, Int.fract u)).2
        ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (L.isDoublePoint_iff_of_eq_add_int _ _ ⌊u⌋).1
          (by rw [Int.fract_add_floor]; exact hd)⟩
      simp only [Function.comp_apply] at hu hz
      have hgap : circleGap (P (σ (c, o))).2 (P z).2 = u - (P (σ (c, o))).2 :=
        circleGap_eq (by linarith [hu.1])
          (by linarith [hu.2, circleGap_le_one (P (σ (c, o))).2 (P (D.visitPerm (σ (c, o)))).2])
          ⟨⌊u⌋, by rw [hz, Int.fract_add_floor]; ring⟩
      have := h₂ z (by rw [hz])
      linarith [hu.2]

/-- A list of the double points by crossing and branch, with the upper branch higher, the signs
of the code and the successor nearest forwards, shows the code as a projection of the link. -/
theorem isProjectionOf_of_visits (hg : L.IsGeneric)
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hinj : Injective P)
    (hrange : ∀ p, p ∈ range P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hpartner : ∀ c, L.shadow (P (c, false)).1 (P (c, false)).2 =
      L.shadow (P (c, true)).1 (P (c, true)).2)
    (hupper : ∀ c, L.curve (P (c, !D.upperVisit c)).1 (P (c, !D.upperVisit c)).2 2 <
      L.curve (P (c, D.upperVisit c)).1 (P (c, D.upperVisit c)).2 2)
    (hsign : ∀ c, 0 < Link.planeCross (deriv (L.shadow (P (c, false)).1) (P (c, false)).2)
      (deriv (L.shadow (P (c, true)).1) (P (c, true)).2))
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ w, (P w).1 ≠ i})
    (hnext : ∀ w, (P (D.visitPerm w)).1 = (P w).1 ∧ ∀ z, (P z).1 = (P w).1 →
      circleGap (P w).2 (P (D.visitPerm w)).2 ≤ circleGap (P w).2 (P z).2) :
    D.IsProjectionOf L :=
  ⟨hg, _, isProjectionVia_of_visits hinj hrange hpartner hupper hsign hfree hnext⟩

/-- A list of visits of a code shows it as the projection at these points, the upper branch
first. -/
theorem IsVisitList.isProjectionVia
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hP : D.IsVisitList L P) :
    D.IsProjectionVia L fun w => P (w.1, xor w.2 (D.isPositive w.1)) :=
  isProjectionVia_of_visits hP.injective hP.mem_range (fun c => hP.partner (c, false))
    hP.upper_lt hP.sign hP.free hP.next_nearest

/-- A code with a list of visits is a projection of the link. -/
theorem IsVisitList.isProjectionOf (hg : L.IsGeneric)
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hP : D.IsVisitList L P) :
    D.IsProjectionOf L :=
  ⟨hg, _, hP.isProjectionVia⟩

end LinkDiagram

end Canon

import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPartMoves

/-!
# The tangle over a disc inside the code of the link with its rim

Let the crossings of a link with a rim drawn above it be marked as seams at the ends on the rim
and otherwise as inner or outer by their places. If every component reaches the disc, the code of
the tangle over the disc is the inner part of the marked code.

## Main results

* `Canon.MarkedCode.IsProjectionOf.exists_visits`: a marked code visits its crossings;
* `Canon.Link.IsTangleIn.isInnerPart`.
-/

noncomputable section

open Set Function Real

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- A list of the crossings that the code follows, with their signs and the count of the free
circles, gives visits of the code at the same parameters. -/
theorem exists_visits_of_followsOrder (hL : L.IsGeneric)
    {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hlist : L.IsCrossingList v)
    (hv : D.FollowsOrder v)
    (hfree : D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i})
    (hsign : ∀ c, (D.isPositive c = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
      (deriv (L.shadow (v (c, false)).1) (v (c, false)).2))) :
    ∃ V : D.Visits L, ∀ x, SameParam (V.strand x) (v x) := by
  let w : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ :=
    fun x => ((v x).1, Int.fract (v x).2)
  have hw : ∀ x, SameParam (w x) (v x) := fun x => L.sameParam_fract' (v x)
  have hmem : ∀ x, (w x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- a double point is at a visit
  have hvisit : ∀ p : Fin L.numComponents × ℝ, L.IsDoublePoint p →
      ∃ z, SameParam (v z) p := by
    rintro p ⟨q, -, hne, hq⟩
    have hne' : ¬ SameParam p q := fun h => hne ⟨h.1.symm, h.symm.2⟩
    rcases lt_or_gt_of_ne (Link.height_ne hq.symm hne') with hz | hz
    · obtain ⟨c, -, hc⟩ := hlist.exists_of_meet q p hq hz
      exact ⟨(c, false), hc⟩
    · obtain ⟨c, hc, -⟩ := hlist.exists_of_meet p q hq.symm hz
      exact ⟨(c, true), hc⟩
  have hinj : Injective w := fun x y h =>
    hlist.eq_of_sameParam x y ((hw x).symm.trans (h ▸ hw y))
  have hdouble : ∀ x, L.IsDoublePoint (w x) := by
    rintro ⟨c, b⟩
    have hmeet : L.shadow (v (c, !b)).1 (v (c, !b)).2 = L.shadow (v (c, b)).1 (v (c, b)).2 := by
      cases b
      exacts [hlist.shadow_eq c, (hlist.shadow_eq c).symm]
    refine L.isDoublePoint_of_eq (hmeet.trans (L.shadow_eq_of_sameParam (hw _))) fun h => ?_
    have := hlist.eq_of_sameParam (c, !b) (c, b)
      (SameParam.trans (q := w (c, b)) ⟨h.1, h.2⟩ (hw _))
    simp at this
  refine ⟨{
    generic := hL
    strand := w
    injective := hinj
    mem_range := fun p => ⟨?_, ?_⟩
    meets := fun c => ?_
    higher := fun c => ?_
    positive := fun c => ?_
    next := fun c b => ?_
    free := hfree }, hw⟩
  · rintro ⟨x, rfl⟩
    exact ⟨hmem x, hdouble x⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨z, hz⟩ := hvisit p hd
    exact ⟨z, L.eq_of_sameParam_of_mem (hmem z) hp ((hw z).trans hz)⟩
  · rw [← L.shadow_eq_of_sameParam (hw _), ← L.shadow_eq_of_sameParam (hw _)]
    exact hlist.shadow_eq c
  · rw [← L.curve_eq_of_sameParam (hw _), ← L.curve_eq_of_sameParam (hw _)]
    exact hlist.height_lt c
  · rw [← L.deriv_shadow_eq_of_sameParam (hw _), ← L.deriv_shadow_eq_of_sameParam (hw _)]
    exact hsign c
  · obtain ⟨y, hy, hyc, hmin⟩ := hv.2 (c, b)
    obtain ⟨k, hk⟩ := exists_add_circleGap (w (c, b)).2 (w y).2
    refine ⟨y.1, y.2, hy, hyc, _, circleGap_pos _ _, circleGap_le_one _ _, ⟨k, hk⟩,
      fun u hu hd => ?_⟩
    obtain ⟨z, hz⟩ := hvisit _ hd
    obtain ⟨-, l, hl⟩ := (hw z).trans hz
    have hgap : circleGap (w (c, b)).2 (w z).2 = u - (w (c, b)).2 :=
      circleGap_eq (sub_pos.2 hu.1) (by linarith [hu.2, circleGap_le_one (w (c, b)).2 (w y).2])
        ⟨l, by linarith⟩
    have hfr : ∀ a b : ℝ, circleGap (Int.fract a) (Int.fract b) = circleGap a b := fun a b => by
      rw [Int.fract, Int.fract, sub_eq_add_neg a, sub_eq_add_neg b, ← Int.cast_neg,
        ← Int.cast_neg, circleGap_add_int_left, circleGap_add_int_right]
    have hle := hmin z hz.1
    rw [← hfr (v (c, b)).2 (v y).2, ← hfr (v (c, b)).2 (v z).2] at hle
    simp only [w] at hgap hu
    linarith [hu.2]

end LinkDiagram

namespace MarkedCode

variable {κ : Type*} {X : MarkedCode κ} {L : Link} {μ : Fin L.numComponents × ℝ → κ}

/-- A marked code visits its crossings, each marked by its lower branch. -/
theorem IsProjectionOf.exists_visits (hX : X.IsProjectionOf L μ)
    (hμ : ∀ p q, SameParam p q → μ p = μ q) :
    ∃ V : X.diagram.Visits L, ∀ c, X.mark c = μ (V.strand (c, false)) := by
  obtain ⟨hD, v, hlist, hv, hfree, hsign, hmark⟩ := hX
  obtain ⟨V, hV⟩ := LinkDiagram.exists_visits_of_followsOrder hD.1 hlist hv hfree hsign
  exact ⟨V, fun c => (hmark c).trans (hμ _ _ (hV _).symm)⟩

end MarkedCode

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}

/-- The rim of a disc at a height above its ends. -/
abbrev IsRimList.rimData (he : L.IsRimList c r e) (hr : 0 < r) (H : ℝ)
    (hH : ∀ j, (e j).1 2 < H) : L.RimData Unit where
  centre _ := c
  radius _ := r
  size _ := m
  ends _ := e
  height := H
  radius_pos _ := hr
  isRimList _ := he
  apart _ _ _ _ _ := rfl
  height_lt _ := hH

/-- A component that reaches the disc is free of crossings in the code of the link with the rim
exactly if it lies inside the disc away from the crossings of the tangle. -/
private theorem IsTangleIn.forall_ne_inner_iff {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle) {he : L.IsRimList c r e} {hr : 0 < r} {H : ℝ}
    {hH : ∀ j, (e j).1 2 < H} {D : LinkDiagram} (V : D.Visits (he.rimData hr H hH).link)
    (i : Fin L.numComponents) (hreach : ∃ s, L.shadow i s ∈ roundDisc c r) :
    (∀ z, (V.strand z).1 ≠ (he.rimData hr H hH).inner i) ↔ ∀ s, L.shadow i s ∈
      (show PictureRegion T.numCrossings from ⟨c, r, fun x => .crossing (point x)⟩).interior := by
  let C := he.rimData hr H hH
  have hlist := RimData.isCrossingList_strand V
  have hp := hT.isPiece
  constructor
  · intro h s
    have hno : ∀ t, L.shadow i t ∈ openRoundDisc c r := by
      have hcirc : ∀ t, ((L.shadow i t).1 - c.1) ^ 2 + ((L.shadow i t).2 - c.2) ^ 2 ≠ r ^ 2 :=
        fun t ht => by
        obtain ⟨j, hj⟩ := he.2.1 i t ht
        obtain ⟨σ, hσ⟩ := C.exists_seams V
        refine h (σ () j, false) (C.link.eq_imp _ (C.inner i) (V.strand (σ () j, false)).2 t ?_).1
        exact (hσ () j).2.1.trans (hj.trans (congrFun (C.curve_inner i) t).symm)
      intro t
      obtain ⟨t₀, ht₀⟩ := hreach
      by_contra ht
      have hcont : Continuous fun u =>
          ((L.shadow i u).1 - c.1) ^ 2 + ((L.shadow i u).2 - c.2) ^ 2 := by
        have h := (L.contDiff_shadow_infty i).continuous
        exact ((h.fst.sub continuous_const).pow 2).add ((h.snd.sub continuous_const).pow 2)
      obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hcont.continuousOn
        (show r ^ 2 ∈ uIcc (((L.shadow i t₀).1 - c.1) ^ 2 + ((L.shadow i t₀).2 - c.2) ^ 2)
          (((L.shadow i t).1 - c.1) ^ 2 + ((L.shadow i t).2 - c.2) ^ 2) from
          mem_uIcc.2 (.inl ⟨ht₀, not_lt.1 ht⟩))
      exact hcirc u hu
    refine ⟨hno s, fun hs => ?_⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hs
    obtain ⟨hk, u, w, positive, hu, hw, hz, -, -, hon, hlist'⟩ :=
      (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
    rcases hon i s (mem_singleton_iff.1 hx) with h' | h'
    · obtain ⟨h4, ι, hι⟩ := C.exists_crossing V (hp.isHoleList x)
      have hc := (hι 1).1
      rw [hlist' 1] at hc
      have hc' : C.link.curve (V.strand (ι, true)).1 (V.strand (ι, true)).2 =
          C.link.curve (C.inner i) s := by rw [C.curve_inner, h']; exact hc
      exact h _ (C.link.eq_imp _ _ _ _ hc').1
    · obtain ⟨h4, ι, hι⟩ := C.exists_crossing V (hp.isHoleList x)
      have hc := (hι 0).1
      rw [hlist' 0] at hc
      have hc' : C.link.curve (V.strand (ι, false)).1 (V.strand (ι, false)).2 =
          C.link.curve (C.inner i) s := by rw [C.curve_inner, h']; exact hc
      exact h _ (C.link.eq_imp _ _ _ _ hc').1
  · rintro h ⟨k, b⟩ hz
    have hs := V.meets k
    set z := V.strand (k, b)
    obtain ⟨i', hi'⟩ | ⟨a, ha⟩ := C.cases_component (V.strand (k, !b)).1
    · have hsh : L.shadow i z.2 = L.shadow i' (V.strand (k, !b)).2 := by
        rw [← C.shadow_inner, ← C.shadow_inner, hi', ← hz]
        cases b
        exacts [hs.symm, hs]
      have hcu := hp.simple i i' _ _ (h z.2) hsh
      have := congrArg Prod.snd (hlist.eq_of_sameParam (k, b) (k, !b)
        ((SameParam.trans (q := (C.inner i, z.2)) ⟨hz, 0, by simp [z]⟩
          (C.sameParam_inner_iff.2 (L.eq_imp _ _ _ _ hcu))).trans ⟨hi', 0, by simp⟩))
      simp at this
    · have hsh : C.link.shadow (C.rim a) (V.strand (k, !b)).2 = L.shadow i z.2 := by
        rw [← C.shadow_inner, ha, ← hz]
        cases b
        exacts [hs, hs.symm]
      refine (show _ < r ^ 2 from (h z.2).1).ne ?_
      rw [← hsh, C.shadow_rim]
      exact C.rimCurve_on_circle a _

/-- The rim has crossings exactly if the disc has ends. -/
private theorem IsRimList.forall_ne_rim_iff {he : L.IsRimList c r e} {hr : 0 < r} {H : ℝ}
    {hH : ∀ j, (e j).1 2 < H} {D : LinkDiagram} (V : D.Visits (he.rimData hr H hH).link) :
    (∀ z, (V.strand z).1 ≠ (he.rimData hr H hH).rim ()) ↔ m = 0 := by
  let C := he.rimData hr H hH
  have hlist := RimData.isCrossingList_strand V
  obtain ⟨σ, hσ⟩ := C.exists_seams V
  refine ⟨fun h => by_contra fun hm => h _ (hσ () ⟨0, Nat.pos_of_ne_zero hm⟩).1, ?_⟩
  rintro rfl ⟨k, b⟩ hz
  replace hz : (V.strand (k, b)).1 = C.rim () := hz
  have hs := V.meets k
  obtain ⟨i', hi'⟩ | ⟨a, ha⟩ := C.cases_component (V.strand (k, !b)).1
  · have hsh : C.link.shadow (C.rim ()) (V.strand (k, b)).2 =
        L.shadow i' (V.strand (k, !b)).2 := by
      rw [← C.shadow_inner, hi', ← hz]
      cases b
      exacts [hs.symm, hs]
    obtain ⟨j, -⟩ := C.exists_end_of_meet hsh
    exact j.elim0
  · have hsh : C.link.shadow (C.rim ()) (V.strand (k, b)).2 =
        C.link.shadow (C.rim a) (V.strand (k, !b)).2 := by
      have hm : C.link.shadow (V.strand (k, b)).1 (V.strand (k, b)).2 =
          C.link.shadow (V.strand (k, !b)).1 (V.strand (k, !b)).2 := by
        cases b
        exacts [hs.symm, hs]
      rw [hz, ← ha] at hm
      exact hm
    have := congrArg Prod.snd (hlist.eq_of_sameParam (k, b) (k, !b)
      ((SameParam.trans (q := (C.rim (), (V.strand (k, b)).2)) ⟨hz, 0, by simp⟩
        (C.rim_eq_of_meet hsh)).trans ⟨ha, 0, by simp⟩))
    simp at this

/-- **The tangle over a disc is the inner part.** In a marked code of the link with the rim, seams
at the ends, other crossings inner or outer by their places, the code of the tangle over the disc
is the inner part, if every component reaches the disc. -/
theorem IsTangleIn.isInnerPart {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle) (he : L.IsRimList c r e) (hr : 0 < r) {H : ℝ}
    (hH : ∀ j, (e j).1 2 < H) (hreach : ∀ i, ∃ s, L.shadow i s ∈ roundDisc c r)
    {μ : Fin (he.rimData hr H hH).link.numComponents × ℝ → TangleMark m}
    (hμ : ∀ p q, SameParam p q → μ p = μ q)
    (hseam : ∀ j i s, L.curve i s = (e j).1 → μ ((he.rimData hr H hH).inner i, s) = .seam j)
    (hside : ∀ i s i' s', L.shadow i s = L.shadow i' s' → L.curve i s 2 < L.curve i' s' 2 →
      L.shadow i s ∈ openRoundDisc c r ∧ μ ((he.rimData hr H hH).inner i, s) = .inner ∨
        L.shadow i s ∉ roundDisc c r ∧ μ ((he.rimData hr H hH).inner i, s) = .outer)
    {X : MarkedCode (TangleMark m)}
    (hX : X.IsProjectionOf (he.rimData hr H hH).link μ) : X.IsInnerPart T := by
  classical
  set C := he.rimData hr H hH
  obtain ⟨V, hmark⟩ := hX.exists_visits hμ
  have hlist := RimData.isCrossingList_strand V
  have hp := hT.isPiece
  choose σ hσ using C.exists_seams V
  choose h4 ι hι using fun x => C.exists_crossing V
    (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
  have hinner : ∀ x, ∃ i s, SameParam (V.strand (ι x, false)) (C.inner i, s) ∧
      L.curve i s = (ends x 0).1 ∧ L.shadow i s = point x ∧
      ∀ i' s', L.shadow i' s' = point x → L.curve i' s' 2 ≤ (ends x 0).1 2 →
        L.curve i' s' = (ends x 0).1 := by
    intro x
    obtain ⟨hk, u, w, positive, hu, hw, hz, -, -, honly, hlist'⟩ :=
      (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
    have h0 : (ends x 0).1 = L.curve w.1 w.2 := by rw [hlist' 0]; rfl
    have hc := (hι x 0).1
    refine ⟨w.1, w.2, C.link.eq_imp _ _ _ _ ?_, h0.symm, hw, fun i' s' hs hz' => ?_⟩
    · rw [C.curve_inner, ← h0, ← hc]
      rfl
    · rw [h0] at hz' ⊢
      refine (honly i' s' hs).resolve_left fun h => ?_
      rw [h] at hz'
      linarith
  have hpointinj : Injective point := fun x y h => by_contra fun hne =>
    Set.disjoint_singleton.1 (hp.proper.disjoint hne) h
  have hshape : ∀ x, X.mark (ι x) = .inner := by
    intro x
    obtain ⟨i, s, hs, hcu, hsh, -⟩ := hinner x
    obtain ⟨hk, u, w, positive, hu, hw, hz, -, -, -, hlist'⟩ :=
      (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
    have hin : L.shadow i s ∈ openRoundDisc c r :=
      hsh ▸ hp.proper.subset x (mem_singleton _)
    rw [hmark, hμ _ _ hs]
    rcases hside i s u.1 u.2 (hsh.trans hu.symm)
      (by rw [hcu, hlist' 0]; exact hz) with h | h
    · exact h.2
    · exact absurd (le_of_lt (α := ℝ) hin) h.1
  have hσlow : ∀ j, ∃ i s, SameParam (V.strand (σ () j, false)) (C.inner i, s) ∧
      L.curve i s = (e j).1 := fun j => by
    obtain ⟨i, s, hs, -⟩ := he.1 j
    exact ⟨i, s, C.link.eq_imp _ _ _ _ (by rw [(hσ () j).2.1, C.curve_inner, hs]), hs⟩
  have hσmark : ∀ j, X.mark (σ () j) = .seam j := fun j => by
    obtain ⟨i, s, hs, hcu⟩ := hσlow j
    rw [hmark, hμ _ _ hs]
    exact hseam j i s hcu
  -- every crossing is a seam, a crossing of the tangle or an outer one
  have hcases : ∀ k, (∃ j, k = σ () j) ∨ (∃ x, k = ι x) ∨ X.mark k = .outer := by
    intro k
    obtain ⟨i, hi⟩ | ⟨a, ha⟩ := C.cases_component (V.strand (k, false)).1
    swap
    · -- the rim is on top
      have hlt := V.higher k
      have hsh := V.meets k
      rw [← ha] at hlt hsh
      obtain ⟨i, hi⟩ | ⟨a', ha'⟩ := C.cases_component (V.strand (k, true)).1
      · rw [← hi] at hlt hsh
        rw [C.shadow_inner] at hsh
        rw [C.curve_inner, C.curve_rim] at hlt
        obtain ⟨j, hj⟩ := C.exists_end_of_meet hsh.symm
        rw [← hj] at hlt
        have := hH j
        simp [RimData.rimCurve, C, IsRimList.rimData] at hlt
        linarith
      · rw [← ha'] at hlt hsh
        have hs := C.rim_eq_of_meet hsh
        rw [C.link.curve_eq_of_sameParam hs] at hlt
        exact absurd hlt (lt_irrefl _)
    set s := (V.strand (k, false)).2
    have hlow : SameParam (V.strand (k, false)) (C.inner i, s) := ⟨hi.symm, 0, by simp [s]⟩
    have hlt := V.higher k
    have hsh := V.meets k
    rw [← hi, C.shadow_inner] at hsh
    rw [← hi, C.curve_inner] at hlt
    obtain ⟨i', hi'⟩ | ⟨a, ha⟩ := C.cases_component (V.strand (k, true)).1
    swap
    · rw [← ha] at hsh
      obtain ⟨j, hj⟩ := C.exists_end_of_meet hsh
      refine .inl ⟨j, congrArg Prod.fst (hlist.eq_of_sameParam (k, false) (σ () j, false)
        (hlow.trans ?_))⟩
      obtain ⟨i'', s'', hs'', hcu⟩ := hσlow j
      refine SameParam.trans (C.sameParam_inner_iff.2 (L.eq_imp _ _ _ _ ?_)) hs''.symm
      rw [hcu]
      exact hj.symm
    rw [← hi', C.shadow_inner] at hsh
    rw [← hi', C.curve_inner] at hlt
    rcases hside i s i' _ hsh.symm hlt with ⟨hin, -⟩ | ⟨-, hout⟩
    swap
    · exact .inr (.inr (by rw [hmark, hμ _ _ hlow]; exact hout))
    refine .inr (.inl ?_)
    obtain ⟨x, hx⟩ : ∃ x, point x = L.shadow i s := by
      by_contra hno
      have hint : L.shadow i s ∈
          (show PictureRegion T.numCrossings from ⟨c, r, fun x => .crossing (point x)⟩).interior :=
              by
        refine ⟨hin, fun h => ?_⟩
        obtain ⟨x, hx⟩ := mem_iUnion.1 h
        exact hno ⟨x, (mem_singleton_iff.1 hx).symm⟩
      exact hlt.ne (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2)
        (hp.simple i i' s _ hint hsh.symm))
    refine ⟨x, congrArg Prod.fst (hlist.eq_of_sameParam (k, false) (ι x, false) (hlow.trans ?_))⟩
    obtain ⟨i₀, s₀, hs₀, hcu, -, honly⟩ := hinner x
    refine SameParam.trans (C.sameParam_inner_iff.2 (L.eq_imp _ _ _ _ ?_)) hs₀.symm
    rw [hcu]
    obtain ⟨hk, u, w, positive, hu, hw, hz, -, -, hon, hlist'⟩ :=
      (show L.IsSlotList (point x) (ends x) from hp.isHoleList x)
    have h0 : (ends x 0).1 = L.curve w.1 w.2 := by rw [hlist' 0]; rfl
    rcases hon i s hx.symm with h | h
    · exfalso
      rcases hon i' _ (hsh.trans hx.symm) with h' | h' <;> rw [h, h'] at hlt
      · exact lt_irrefl _ hlt
      · linarith
    · rw [h, h0]
  have hφ : ∀ z : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m,
      C.link.curve (V.slotParam (X.innerPlace T ι (σ ()) (ArcCode.crossingPointEquiv _ m z))).1
          (V.slotParam (X.innerPlace T ι (σ ()) (ArcCode.crossingPointEquiv _ m z))).2 =
        (setsOff (fun x => ends x) e z).1 ∧
      X.diagram.isOutgoing (X.innerPlace T ι (σ ()) (ArcCode.crossingPointEquiv _ m z)) =
        (setsOff (fun x => ends x) e z).2 := by
    rintro (⟨x, j⟩ | o)
    · exact hι x j
    · show C.link.curve (V.slotParam (σ () o, MarkedCode.seamSlot (T.isInward o))).1
          (V.slotParam (σ () o, MarkedCode.seamSlot (T.isInward o))).2 = (e o).1 ∧
        X.diagram.isOutgoing (σ () o, MarkedCode.seamSlot (T.isInward o)) = !(e o).2
      rw [hT.isInward_eq]
      cases hf : (e o).2 <;> exact ⟨(hσ () o).2.1, rfl⟩
  refine ⟨ι, σ (), fun x y h => hpointinj ?_, fun k => ?_, fun k j => ?_, fun x => ?_, fun z => ?_,
    fun i j hij => ?_, ?_⟩
  · obtain ⟨i, s, hs, -, hsh, -⟩ := hinner x
    obtain ⟨i', s', hs', -, hsh', -⟩ := hinner y
    rw [h] at hs
    rw [← hsh, ← hsh', L.shadow_eq_of_sameParam (C.sameParam_inner_iff.1 (hs.symm.trans hs'))]
  · constructor
    · intro hk
      rcases hcases k with ⟨j, rfl⟩ | ⟨x, rfl⟩ | h
      · simp [hσmark] at hk
      · exact ⟨x, rfl⟩
      · simp [h] at hk
    · rintro ⟨x, rfl⟩
      exact hshape x
  · constructor
    · intro hk
      rcases hcases k with ⟨j', rfl⟩ | ⟨x, rfl⟩ | h
      · rw [hσmark] at hk
        obtain rfl : j' = j := by simpa using hk
        rfl
      · simp [hshape] at hk
      · simp [h] at hk
    · rintro rfl
      exact hσmark j
  · rw [hT.isPositive_eq]
    exact (hι x 1).2
  · obtain ⟨z, rfl⟩ := (ArcCode.crossingPointEquiv _ m).surjective z
    rw [← (ArcCode.crossingPointEquiv _ m).apply_symm_apply (T.edge _)]
    have harc : ∀ z, (setsOff (fun x => ends x) e (tangleArc T z)).2 =
        !(setsOff (fun x => ends x) e z).2 := hp.arc_flag
    suffices key : ∀ z, (setsOff (fun x => ends x) e z).2 = true →
        X.diagram.edge (X.innerPlace T ι (σ ()) (ArcCode.crossingPointEquiv _ m z)) =
          X.innerPlace T ι (σ ()) (ArcCode.crossingPointEquiv _ m (tangleArc T z)) by
      cases hz : (setsOff (fun x => ends x) e z).2 with
      | true => exact key z hz
      | false =>
        have := key (tangleArc T z) (by
          rw [harc, hz]; rfl)
        rw [show tangleArc T (tangleArc T z) = z from hp.arc_arc z] at this
        rw [← this, X.diagram.edge_edge]
        rfl
    intro z hz
    refine C.edge_eq_of_runsThrough V (hp.runsThrough z hz) hp.simple ?_ (hφ z).1
      ((hφ z).2.trans hz) (hφ _).1
      (by rw [(hφ _).2, harc, hz]; rfl)
    intro a P hP hc
    exact (show _ < r ^ 2 from hP.1).ne hc
  · -- the rim
    have hji : finRotate m j = i := by
      have hval : ((i : ℕ) + (m - 1)) % m = j := by
        simpa [UnorientedVirtualTangleDiagram.turn] using
          congrArg (Sum.elim (fun _ => 0) Fin.val) hij
      rcases m with _ | m
      · exact i.elim0
      rw [finRotate_apply]
      refine Fin.ext ?_
      rw [Fin.val_add_one]
      split_ifs with hlast
      · simp only [Fin.ext_iff, Fin.val_last] at hlast
        rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
        · exact h.symm
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
      · simp only [Fin.ext_iff, Fin.val_last] at hlast
        rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
        · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
    have h := (hσ () j).2.2.2
    rw [hji] at h
    have e₁ : ∀ o, ((σ () o, MarkedCode.seamSlot (T.isInward o) + 1) :
        Fin X.diagram.numCrossings × Fin 4) = (σ () o, if (e o).2 then 1 else 3) := fun o => by
      rw [hT.isInward_eq]
      cases (e o).2 <;> rfl
    have e₃ : ∀ o, ((σ () o, MarkedCode.seamSlot (T.isInward o) + 3) :
        Fin X.diagram.numCrossings × Fin 4) = (σ () o, if (e o).2 then 3 else 1) := fun o => by
      rw [hT.isInward_eq]
      cases (e o).2 <;> rfl
    rw [e₁, e₃]
    exact (congrArg X.diagram.edge h.symm).trans (X.diagram.edge_edge _)
  · -- the free circles
    have hfree := fun i => hT.forall_ne_inner_iff V i (hreach i)
    have hrim := IsRimList.forall_ne_rim_iff V
    rw [V.free, ← Nat.card_congr (Equiv.subtypeEquiv
        (q := fun i => ∀ x, (V.strand x).1 ≠ i) C.compEquiv fun _ => Iff.rfl :
      {z : Fin L.numComponents ⊕ Unit // ∀ x, (V.strand x).1 ≠ C.compEquiv z} ≃ _),
      Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    congr 1
    · let R : PictureRegion T.numCrossings := ⟨c, r, fun x => .crossing (point x)⟩
      have hcard : Nat.card {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ R.interior} =
          T.numFreeCircles := by
        rw [show T.numFreeCircles = Nat.card (Fin T.numFreeCircles) by simp]
        symm
        have hex : ∀ z, ∃ i, circle z = range (L.curve i) ∧ ∀ s, L.shadow i s ∈ R.interior :=
          fun z => hp.range_circle.subset (mem_range_self z)
        choose g hg hgin using hex
        refine Nat.card_eq_of_bijective (fun z => ⟨g z, hgin z⟩) ⟨fun a b h => hp.circle_injective
          (by rw [hg, hg, show g a = g b from congrArg Subtype.val h]), fun ⟨i, hi⟩ => ?_⟩
        obtain ⟨z, hz⟩ := hp.range_circle.symm.subset
          (show range (L.curve i) ∈ {X | ∃ j, X = range (L.curve j) ∧
            ∀ s, L.shadow j s ∈ R.interior} from ⟨i, rfl, hi⟩)
        refine ⟨z, Subtype.ext ?_⟩
        obtain ⟨s, hs⟩ := (show L.curve i 0 ∈ range (L.curve (g z)) by
          rw [← hg, hz]; exact mem_range_self _)
        exact (L.eq_imp _ _ _ _ hs).1
      rw [← hcard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun i => (hfree i).symm)
    · split_ifs with h
      · exact (Nat.card_eq_one_iff_exists.2 ⟨⟨(), hrim.2 h⟩, fun _ => rfl⟩).symm
      · exact (Nat.card_eq_zero.2 (Or.inl ⟨fun a => h (hrim.1 a.2)⟩)).symm

end Link

end Canon

end

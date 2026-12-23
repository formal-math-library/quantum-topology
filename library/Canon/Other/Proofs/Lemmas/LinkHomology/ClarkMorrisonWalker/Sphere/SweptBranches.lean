import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptSides

/-!
# A branch of the rest met by the top on either side of a crossing

In two bends the top crosses one branch of the rest, in the first on one side of a crossing of the
rest and in the second on the other, with equal signs and with nothing between. Then the tops are
over different points above all of the branch between, so each place on the axis over which they
agree is on one side of the three crossings.

## Main definitions

* `Link.FarArc.restGap`: how far a point is from the line of the top.

## Main results

* `Link.FarArc.IsTurnPair.fst_lt_iff_of_branch`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

open LinkDiagram (isUpper sideSlot)

/-- A slot is the side slot of its visit, ahead or behind as it is outgoing or not. -/
theorem LinkDiagram.sideSlot_isUpper {D : LinkDiagram} (x : Fin D.numCrossings × Fin 4) :
    D.sideSlot (x.1, isUpper x) (D.isOutgoing x) = x.2 := by
  cases h : D.isOutgoing x
  · exact (congrArg Prod.snd (LinkDiagram.eq_inSlot_of_not_isOutgoing h)).symm
  · exact (congrArg Prod.snd (LinkDiagram.eq_outSlot_of_isOutgoing h)).symm

namespace Link

/-- At a simple zero a function has the sign of its slope on the side where it has no other
zero. -/
theorem deriv_mul_pos_of_zero {f : ℝ → ℝ} {D t u : ℝ} (hf : Continuous f)
    (hD : HasDerivAt f D t) (hD0 : D ≠ 0) (h0 : f t = 0)
    (hne : ∀ w ∈ uIcc t u, w ≠ t → f w ≠ 0) (hut : u ≠ t) : 0 < D * f u * (u - t) := by
  have hu : f u ≠ 0 := hne u right_mem_uIcc hut
  refine (mul_ne_zero (mul_ne_zero hD0 hu) (sub_ne_zero.2 hut)).lt_or_gt.resolve_left fun hneg => ?_
  have hpath : Tendsto (fun η : ℝ => t + η * (u - t)) (𝓝[>] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun η : ℝ => t + η * (u - t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : (0 : ℝ) < η) e
      exact mul_ne_zero hη.ne' (sub_ne_zero.2 hut) (by
        have : t + η * (u - t) = t := e
        linarith)
  have hev := ((hasDerivAt_iff_tendsto_slope.1 hD).comp hpath).mul_const D |>.eventually
    (eventually_gt_nhds (mul_self_pos.2 hD0))
  obtain ⟨η, hη, hη0, hη1⟩ :=
    (hev.and (eventually_mem_set.2 (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  simp only [Function.comp_apply, slope_def_field, h0, sub_zero, add_sub_cancel_left] at hη
  set w := t + η * (u - t) with hw
  have hwu : f w * (u - t) * D > 0 := by
    have he : f w * (u - t) * D = f w / (η * (u - t)) * D * (η * (u - t) ^ 2) := by
      field_simp [sub_ne_zero.2 hut, hη0.ne']
    rw [he]
    exact mul_pos hη (by positivity [sub_ne_zero.2 hut])
  have hfw : f w * f u < 0 := by
    by_contra hge
    nlinarith [mul_nonneg (not_lt.1 hge) (sq_nonneg ((u - t) * D))]
  obtain ⟨v, hv, hv0⟩ := intermediate_value_uIcc hf.continuousOn (show (0 : ℝ) ∈ uIcc (f w) (f u)
    from mem_uIcc.2 ((mul_neg_iff.1 hfw).symm.imp (fun ⟨e₁, e₂⟩ => ⟨e₁.le, e₂.le⟩)
      fun ⟨e₁, e₂⟩ => ⟨e₂.le, e₁.le⟩))
  have hwt : t < w ∧ w ≤ u ∨ u ≤ w ∧ w < t := by
    rcases hut.lt_or_gt with hlt | hlt
    · exact .inr ⟨by nlinarith, by nlinarith⟩
    · exact .inl ⟨by nlinarith, by nlinarith⟩
  rcases hwt with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [uIcc_of_le h₂] at hv
    exact hne v (by rw [uIcc_of_le (h₁.le.trans h₂)]; exact ⟨h₁.le.trans hv.1, hv.2⟩)
      (h₁.trans_le hv.1).ne' hv0
  · rw [uIcc_of_ge h₁] at hv
    exact hne v (by rw [uIcc_of_ge (h₁.trans h₂.le)]; exact ⟨hv.1, hv.2.trans h₂.le⟩)
      (hv.2.trans_lt h₂).ne hv0

namespace FarArc

variable {L : Link} (F : L.FarArc)

/-- How far above the line of the top with the factor `A` a point of a component lies. -/
def restGap (A : ℝ → ℝ) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  L.curve i t 1 - F.height * A (L.curve i t 0)

theorem hasDerivAt_restGap {A : ℝ → ℝ} (hA : Differentiable ℝ A) (i : Fin L.numComponents)
    (t : ℝ) : HasDerivAt (F.restGap A i)
      (deriv (fun s => L.curve i s 1) t -
        F.height * deriv A (L.curve i t 0) * deriv (fun s => L.curve i s 0) t) t := by
  have hc : ∀ j, HasDerivAt (fun s => L.curve i s j) (deriv (fun s => L.curve i s j) t) t :=
    fun j => ((contDiff_euclidean.1 (L.smooth i) j).differentiable (by simp) t).hasDerivAt
  exact ((hc 1).sub (((hA _).hasDerivAt.comp t (hc 0)).const_mul F.height)).congr_deriv (by ring)

theorem continuous_restGap {A : ℝ → ℝ} (hA : Differentiable ℝ A) (i : Fin L.numComponents) :
    Continuous (F.restGap A i) :=
  continuous_iff_continuousAt.2 fun t => (F.hasDerivAt_restGap hA i t).continuousAt

variable {θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}
  {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'} {D D' : LinkDiagram}
  (V : D.Drawing (F.bentLink θ d hd hf)) (V' : D'.Drawing (F.bentLink θ' d' hd' hf'))
  {a b : ℝ} {U : Set (ℝ × ℝ)}

/-- An unswitched crossing that two drawings have at one place is made of the same two strands. -/
theorem sameParam_strand_of_notMem {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hc : c ∉ F.switched V) (hc' : c' ∉ F.switched V')
    (he : V'.crossingPoint c' = V.crossingPoint c) (β : Bool) :
    SameParam (n := L.numComponents) (V.strand (c, β)) (V'.strand (c', β)) := by
  have hz : ∀ γ, ∃ δ, SameParam (n := L.numComponents) (V.strand (c, δ)) (V'.strand (c', γ)) ∧
      (F.bentLink θ d hd hf).curve (V.strand (c, δ)).1 (V.strand (c, δ)).2 2 =
        (F.bentLink θ' d' hd' hf').curve (V'.strand (c', γ)).1 (V'.strand (c', γ)).2 2 := by
    intro γ
    have hno : ¬F.OnArc (L := L) (V'.strand (c', γ)).1 (V'.strand (c', γ)).2 := fun h =>
      hc' ((F.mem_switched_iff_onArc V').2 ⟨γ, h⟩)
    obtain ⟨δ, h₁, n, hn⟩ := V.exists_strand_of_shadow_eq (x := c)
      (i := (V'.strand (c', γ)).1) (s := (V'.strand (c', γ)).2) (by
        rw [← he, ← V'.shadow_strand c' γ]
        exact (F.shadow_bentLink_of_not_onArc hno).trans (F.shadow_bentLink_of_not_onArc hno).symm)
    have hno' : ¬F.OnArc (L := L) (V.strand (c, δ)).1 (V.strand (c, δ)).2 := fun h =>
      hc ((F.mem_switched_iff_onArc V).2 ⟨δ, h⟩)
    refine ⟨δ, ⟨h₁, n, hn⟩, ?_⟩
    show F.bentCurve θ d (V.strand (c, δ)).1 (V.strand (c, δ)).2 2 =
      F.bentCurve θ' d' (V'.strand (c', γ)).1 (V'.strand (c', γ)).2 2
    rw [F.bentCurve_of_not_onArc hno, F.bentCurve_of_not_onArc hno']
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) (L.curve_eq_of_sameParam
      (p := V.strand (c, δ)) (q := V'.strand (c', γ)) ⟨h₁, n, hn⟩).symm
  obtain ⟨δ₀, h₀, e₀⟩ := hz false
  obtain ⟨δ₁, h₁, e₁⟩ := hz true
  have hlt := V'.higher c'
  rw [← e₀, ← e₁] at hlt
  have := V.higher c
  cases δ₀ <;> cases δ₁
  · exact absurd hlt (lt_irrefl _)
  · cases β
    exacts [h₀, h₁]
  · exact absurd hlt (not_lt.2 this.le)
  · exact absurd hlt (lt_irrefl _)

/-- Where the line of the top passes through a point of the rest over the ball the top crosses
it. -/
theorem IsTurnPair.exists_top_of_restGap_eq_zero (hT : F.IsTurnPair a b)
    {i : Fin L.numComponents} {t : ℝ} (hno : ¬F.OnArc i t)
    (h0 : F.restGap (fun x => cos θ + d x) i t = 0) :
    ∃ u, F.OnArc F.component u ∧ (F.bentLink θ d hd hf).shadow F.component u =
      (F.bentLink θ d hd hf).shadow i t := by
  obtain ⟨u, hu, hux⟩ := hT.exists_top (F.abs_apply_zero_le hno)
  refine ⟨u, hu, ?_⟩
  rw [F.shadow_bentLink_of_onArc hu, F.shadow_bentLink_of_not_onArc hno, hux,
    (straight_of_onArc hu (hux ▸ F.abs_apply_zero_le hno)).1]
  exact Prod.ext rfl (by
    show (cos θ + d (L.curve i t 0)) * F.height = L.curve i t 1
    rw [restGap] at h0
    linarith)

/-- On a branch through an unswitched crossing, between a crossing of the top on one side and
anything on the other, the top passes over the branch only at that crossing. -/
theorem IsTurnPair.restGap_ne_zero_of_branch (hT : F.IsTurnPair a b)
    {x : Fin D.numCrossings × Fin 4} (hC : x.1 ∉ F.switched V)
    (hopp : ¬V.EdgeInside (D.opposite x) U) {i : Fin L.numComponents} {s t t₂ : ℝ}
    (hs : SameParam (n := L.numComponents) (V.slotStrand x) (i, s))
    (hout : s < t ↔ D.isOutgoing x = true)
    (hbtw : t < s ∧ s < t₂ ∨ t₂ < s ∧ s < t)
    (hfree : ∀ u ∈ uIoo s t, ¬(F.bentLink θ d hd hf).IsDoublePoint (i, u))
    (hrest : ∀ u ∈ uIcc t t₂, ¬F.OnArc i u ∧ L.shadow i u ∈ U) :
    ∀ u ∈ uIcc t t₂, u ≠ t → F.restGap (fun x => cos θ + d x) i u ≠ 0 := by
  intro u hu hut h0
  obtain ⟨w, hw, he⟩ := hT.exists_top_of_restGap_eq_zero (hd := hd) (hf := hf) F (hrest u hu).1 h0
  have hdbl : (F.bentLink θ d hd hf).IsDoublePoint (i, u) :=
    (F.bentLink θ d hd hf).isDoublePoint_of_eq (q := (F.component, w)) (p := (i, u)) he fun e =>
      not_sameParam_of_onArc (p := (F.component, w)) (r := (i, u)) hw (hrest u hu).1 e
  by_cases hus : u = s
  · subst hus
    obtain ⟨β, h₁, n, hn⟩ := V.exists_strand_of_shadow_eq (i := F.component) (s := w) (x := x.1)
      (by
        rw [he, ← V.shadow_slotStrand x]
        exact (F.bentLink θ d hd hf).shadow_eq_of_sameParam hs)
    exact hC ((F.mem_switched_iff_onArc V).2
      ⟨β, (F.onArc_congr (u := V.strand (x.1, β)) (v := (F.component, w)) ⟨h₁, n, hn⟩).1 hw⟩)
  by_cases hin : u ∈ uIoo s t
  · exact hfree u hin hdbl
  -- so the opposite edge would be drawn in the set
  have hside : (decide (s < u)) = !D.isOutgoing x := by
    rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [uIcc_of_le (h₁.trans h₂).le] at hu
      rw [uIoo_of_gt h₁] at hin
      have : s < u := (not_le.1 fun hle => hin ⟨hu.1.lt_of_ne' hut, hle.lt_of_ne hus⟩)
      rw [decide_eq_true this, Bool.eq_false_iff.2 fun e => (hout.2 e).not_gt h₁]
      rfl
    · rw [uIcc_of_ge (h₁.trans h₂).le] at hu
      rw [uIoo_of_lt h₂] at hin
      have : u < s := (not_le.1 fun hle => hin ⟨hle.lt_of_ne' hus, hu.2.lt_of_ne hut⟩)
      rw [decide_eq_false this.not_gt, hout.1 h₂]
      rfl
  have hin' := V.edgeInside_sideSlot (x.1, isUpper x) (i := i) (s := s) (t := u) hs (Ne.symm hus)
    hdbl (U := U) fun v hv => by
      have hv' : v ∈ uIcc t t₂ := by
        refine uIcc_subset_uIcc (?_ : s ∈ uIcc t t₂) hu (uIoo_subset_uIcc_self hv)
        rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mem_uIcc.2 (.inl ⟨h₁.le, h₂.le⟩)
        · exact mem_uIcc.2 (.inr ⟨h₁.le, h₂.le⟩)
      rw [F.shadow_bentLink_of_not_onArc (hrest v hv').1]
      exact (hrest v hv').2
  rw [hside, ← D.sideSlot_add_two, D.sideSlot_isUpper] at hin'
  exact hopp hin'

/-- The sign of a crossing of the top over the rest. -/
theorem IsTurnPair.isPositive_iff_restGap (hT : F.IsTurnPair a b) (hs : 0 < sin θ)
    {c : Fin D.numCrossings} (hc : c ∈ F.switched V) {i : Fin L.numComponents} {t : ℝ}
    (hno : ¬F.OnArc i t)
    (ht : SameParam (n := L.numComponents) (V.strand (c, false)) (i, t)) :
    F.restGap (fun x => cos θ + d x) i t = 0 ∧
    ∃ G, HasDerivAt (F.restGap (fun x => cos θ + d x) i) G t ∧ G ≠ 0 ∧
      (D.isPositive c = true ↔
        0 < deriv (fun r => L.curve F.component r 0) (F.topTime V c) * G) := by
  obtain ⟨htop, hτ⟩ := hT.topTime_spec hs V hc
  have hp : F.OnArc F.component (F.topTime V c) :=
    ⟨rfl, 0, by simpa using ⟨hT.first_lt.trans htop.1, htop.2.trans hT.lt_last⟩⟩
  have he : (F.bentLink θ d hd hf).shadow F.component (F.topTime V c) =
      (F.bentLink θ d hd hf).shadow i t :=
    (((F.bentLink θ d hd hf).shadow_eq_of_sameParam hτ).trans (V.meets c)).trans
      ((F.bentLink θ d hd hf).shadow_eq_of_sameParam ht).symm
  obtain ⟨-, hy, -, -, -⟩ := F.top_of_meets hp hno he
  have hA : Differentiable ℝ fun x => cos θ + d x :=
    (differentiable_const _).add (hd.differentiable (by simp))
  have hcross := F.planeCross_top (p := (F.component, F.topTime V c)) (q := (i, t)) hp hno he
  rw [(F.bentLink θ d hd hf).deriv_shadow_eq_of_sameParam hτ,
    (F.bentLink θ d hd hf).deriv_shadow_eq_of_sameParam ht] at hcross
  refine ⟨?_, _, F.hasDerivAt_restGap hA i t, fun h0 => ?_, (V.positive c).trans ?_⟩
  · rw [restGap, hy]
    exact sub_self _
  · refine V.generic.transverse _ _ (V.strand_mem _) (V.strand_mem _)
      (V.injective.ne (by simp : (c, true) ≠ (c, false))) (V.meets c) ?_
    rw [hcross, h0, mul_zero]
  · rw [hcross]

/-- The place on the axis moves in one sense along the top. -/
theorem IsTurnPair.deriv_mul_pos_of_top (hT : F.IsTurnPair a b) {p q : ℝ} (hp : p ∈ Ioo a b)
    (hq : q ∈ Ioo a b) : 0 < deriv (fun r => L.curve F.component r 0) p *
      deriv (fun r => L.curve F.component r 0) q := by
  have hne : ∀ r ∈ Ioo a b, deriv (fun r => L.curve F.component r 0) r ≠ 0 := fun r hr h0 => by
    rcases (hT.deriv_eq_zero_iff r ⟨hT.first_lt.trans hr.1, hr.2.trans hT.lt_last⟩).1 h0 with
      rfl | rfl
    exacts [lt_irrefl _ hr.1, lt_irrefl _ hr.2]
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun t _ => (F.contDiff_axisCoord.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    hne with h | h
  exacts [mul_pos_of_neg_of_neg (h p hp) (h q hq), mul_pos (h p hp) (h q hq)]

/-- A branch of the rest that the top crosses in one bend before an unswitched crossing and in
another, with the same sign, after it, nothing being between: a place on the axis where the
bends agree is on one side of the three crossings. -/
theorem IsTurnPair.fst_lt_iff_of_branch (hT : F.IsTurnPair a b) (hs : 0 < sin θ)
    (hs' : 0 < sin θ') (hU : ∀ p ∈ U, |p.1| < F.radius)
    {x : Fin D.numCrossings × Fin 4} {x' : Fin D'.numCrossings × Fin 4}
    (hC : x.1 ∉ F.switched V) (hC' : x'.1 ∉ F.switched V')
    (hpt : V'.crossingPoint x'.1 = V.crossingPoint x.1) (hCU : V.crossingPoint x.1 ∈ U)
    (hup : isUpper x' = isUpper x) (hout : D'.isOutgoing x' = !D.isOutgoing x)
    (hin : V.EdgeInside x U) (hin' : V'.EdgeInside x' U)
    (hA : (D.edge x).1 ∈ F.switched V) (hAU : V.crossingPoint (D.edge x).1 ∈ U)
    (hB : (D'.edge x').1 ∈ F.switched V') (hBU : V'.crossingPoint (D'.edge x').1 ∈ U)
    (hopp : ¬V.EdgeInside (D.opposite x) U) (hopp' : ¬V'.EdgeInside (D'.opposite x') U)
    (hpos : D'.isPositive (D'.edge x').1 = D.isPositive (D.edge x).1)
    {r : ℝ} (hr : cos θ + d r = cos θ' + d' r) :
    (r < (V.crossingPoint x.1).1 ↔ r < (V.crossingPoint (D.edge x).1).1) ∧
      (r < (V.crossingPoint x.1).1 ↔ r < (V'.crossingPoint (D'.edge x').1).1) := by
  set i : Fin L.numComponents := (V.slotStrand x).1
  set s := (V.slotStrand x).2
  have hs₀ : SameParam (n := L.numComponents) (V.slotStrand x) (i, s) := ⟨rfl, 0, by simp [s]⟩
  have hs₀' : SameParam (n := L.numComponents) (V'.slotStrand x') (i, s) := by
    have := F.sameParam_strand_of_notMem V V' hC hC' hpt (isUpper x)
    rw [← hup] at this
    exact SameParam.trans this.symm (by rw [hup]; exact hs₀)
  obtain ⟨t, hdir, htne, hend, hfree, hW⟩ := V.exists_stretch_inside hin hCU hAU hs₀
  obtain ⟨t₂, hdir', ht₂ne, hend', hfree', hW'⟩ :=
    V'.exists_stretch_inside hin' (hpt.symm ▸ hCU) hBU hs₀'
  have hbtw : t < s ∧ s < t₂ ∨ t₂ < s ∧ s < t := by
    rw [hout] at hdir'
    cases ho : D.isOutgoing x <;> simp only [ho, Bool.not_true, Bool.not_false, iff_true,
      Bool.false_eq_true, iff_false, not_lt] at hdir hdir'
    · exact .inl ⟨hdir.lt_of_ne htne, hdir'⟩
    · exact .inr ⟨hdir'.lt_of_ne ht₂ne, hdir⟩
  have hrs : ¬F.OnArc i s := fun h => hC ((F.mem_switched_iff_onArc V).2 ⟨_, h⟩)
  have hrest : ∀ u ∈ uIcc t t₂, ¬F.OnArc i u ∧ L.shadow i u ∈ U := fun u hu => by
    rcases uIcc_subset_uIcc_union_uIcc (b := s) hu with hu | hu
    · rw [uIcc_comm] at hu
      have hno := mt (F.onArc_iff_of_abs_lt
        (fun v hv => F.abs_apply_zero_lt hU (hW v hv)) hu).1 hrs
      exact ⟨hno, F.shadow_bentLink_of_not_onArc (hd := hd) (hf := hf) hno ▸ hW u hu⟩
    · have hno := mt (F.onArc_iff_of_abs_lt
        (fun v hv => F.abs_apply_zero_lt hU (hW' v hv)) hu).1 hrs
      exact ⟨hno, F.shadow_bentLink_of_not_onArc (hd := hd') (hf := hf') hno ▸ hW' u hu⟩
  have hne := hT.restGap_ne_zero_of_branch F V hC hopp hs₀ hdir hbtw hfree hrest
  have hne' := hT.restGap_ne_zero_of_branch F V' (t := t₂) (t₂ := t) hC' hopp' hs₀' hdir'
    hbtw.symm hfree' (fun u hu => hrest u (uIcc_comm t t₂ ▸ hu))
  -- the branch meets the top at both ends as the lower strand
  have hlow : ∀ {v : ℝ} {E : LinkDiagram} {φ : ℝ} {e : ℝ → ℝ} {he : ContDiff ℝ ∞ e}
      {hφe : F.Fits φ e} (W : E.Drawing (F.bentLink φ e he hφe))
      {y : Fin E.numCrossings × Fin 4}, 0 < sin φ → y.1 ∈ F.switched W →
      W.crossingPoint y.1 ∈ U → ¬F.OnArc i v →
      SameParam (n := L.numComponents) (W.slotStrand y) (i, v) →
      SameParam (n := L.numComponents) (W.strand (y.1, false)) (i, v) := by
    intro v E φ e he hφe W y hφ hy hyU hv hsame
    cases hb : isUpper y
    · simpa only [LinkDiagram.Drawing.slotStrand, hb] using hsame
    · exact absurd ((F.onArc_congr hsame).2
        ((hT.onArc_strand_iff F W hφ (hU _ hyU).le (isUpper y)).2 ⟨hy, hb⟩)) hv
  obtain ⟨hzero, G, hG, hG0, hsign⟩ := hT.isPositive_iff_restGap F V hs hA
    (hrest t left_mem_uIcc).1 (hlow V hs hA hAU (hrest t left_mem_uIcc).1 hend)
  obtain ⟨hzero', G', hG', hG0', hsign'⟩ := hT.isPositive_iff_restGap F V' hs' hB
    (hrest t₂ right_mem_uIcc).1 (hlow V' hs' hB hBU (hrest t₂ right_mem_uIcc).1 hend')
  have hA' : ∀ {φ : ℝ} {e : ℝ → ℝ}, ContDiff ℝ ∞ e →
      Differentiable ℝ fun x => cos φ + e x := fun he =>
    (differentiable_const _).add (he.differentiable (by simp))
  -- nowhere on the branch do the two lines agree
  have hdiff : ∀ u ∈ uIcc t t₂, L.curve i u 0 ≠ r := by
    intro u hu hur
    have hfg : F.restGap (fun x => cos θ + d x) i u = F.restGap (fun x => cos θ' + d' x) i u := by
      simp only [restGap, hur, hr]
    have htt : t ≠ t₂ := by rcases hbtw with h | h <;> linarith
    have hut : u ≠ t := fun e => by
      rw [e, hzero] at hfg
      exact hne' t (uIcc_comm t t₂ ▸ left_mem_uIcc) htt hfg.symm
    have hut₂ : u ≠ t₂ := fun e => by
      rw [e, hzero'] at hfg
      exact hne t₂ right_mem_uIcc htt.symm hfg
    have h₁ := deriv_mul_pos_of_zero (F.continuous_restGap (hA' hd) i) hG hG0 hzero
      (fun v hv => hne v (uIcc_subset_uIcc left_mem_uIcc hu hv)) hut
    have h₂ := deriv_mul_pos_of_zero (F.continuous_restGap (hA' hd') i) hG' hG0' hzero'
      (fun v hv => hne' v (uIcc_subset_uIcc left_mem_uIcc (uIcc_comm t t₂ ▸ hu) hv)) hut₂
    rw [← hfg] at h₂
    have hopposite : (u - t) * (u - t₂) < 0 := by
      rcases le_total t t₂ with hle | hle
      · rw [uIcc_of_le hle] at hu
        exact mul_neg_of_pos_of_neg (sub_pos.2 (hu.1.lt_of_ne' hut))
          (sub_neg.2 (hu.2.lt_of_ne hut₂))
      · rw [uIcc_of_ge hle] at hu
        exact mul_neg_of_neg_of_pos (sub_neg.2 (hu.2.lt_of_ne hut))
          (sub_pos.2 (hu.1.lt_of_ne' hut₂))
    have hGG : G * G' < 0 := by
      by_contra hge
      nlinarith [mul_pos h₁ h₂, mul_nonneg (not_lt.1 hge)
        (sq_nonneg (F.restGap (fun x => cos θ + d x) i u))]
    have hX := hT.deriv_mul_pos_of_top F (hT.topTime_spec hs V hA).1
      (hT.topTime_spec hs' V' hB).1
    rw [hpos] at hsign'
    have hiff := hsign.symm.trans hsign'
    have hXne : deriv (fun r => L.curve F.component r 0) (F.topTime V (D.edge x).1) * G ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul hX.ne') hG0
    rcases hXne.lt_or_gt with hlt | hgt
    · have hle := not_lt.1 (mt hiff.2 hlt.not_gt)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hlt.le hle, mul_neg_of_pos_of_neg hX hGG]
    · nlinarith [mul_pos hgt (hiff.1 hgt), mul_neg_of_pos_of_neg hX hGG]
  have hside : ∀ u ∈ uIcc t t₂, (r < L.curve i s 0 ↔ r < L.curve i u 0) := by
    intro u hu
    have hs_mem : s ∈ uIcc t t₂ := by
      rcases hbtw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_uIcc.2 (.inl ⟨h₁.le, h₂.le⟩)
      · exact mem_uIcc.2 (.inr ⟨h₁.le, h₂.le⟩)
    by_contra hcon
    obtain ⟨v, hv, hvr⟩ := intermediate_value_uIcc
      ((contDiff_euclidean.1 (L.smooth i) 0).continuous.continuousOn)
      (show r ∈ uIcc (L.curve i s 0) (L.curve i u 0) by
        rcases le_or_gt (L.curve i s 0) r with h₁ | h₁ <;>
          rcases le_or_gt (L.curve i u 0) r with h₂ | h₂
        · exact absurd (iff_of_false h₁.not_gt h₂.not_gt) hcon
        · exact mem_uIcc.2 (.inl ⟨h₁, h₂.le⟩)
        · exact mem_uIcc.2 (.inr ⟨h₂, h₁.le⟩)
        · exact absurd (iff_of_true h₁ h₂) hcon)
    exact hdiff v (uIcc_subset_uIcc hs_mem hu hv) hvr
  rw [← F.apply_zero_of_sameParam V hs₀, ← F.apply_zero_of_sameParam V hend,
    ← F.apply_zero_of_sameParam V' hend']
  exact ⟨hside t left_mem_uIcc, hside t₂ right_mem_uIcc⟩

end FarArc

end Link

end Canon

end

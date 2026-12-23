import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Members
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureFraming
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister

/-!
# Turns plus writhe along a framed motion

The framing numbers and linking numbers of a closed-up framed motion do not change. At a generic
time they add up to the writhe of the closed-up diagram and the turns of the framing, and the
crossings outside the tangle stand still, so the turns plus the writhe of the tangle are the same
at both ends.
-/

noncomputable section

open scoped ContDiff
open Function Filter Topology Finset
open Canon.Link (planeCross)

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} {G : T.Motion} {W : T.Component → ℝ × ℝ → E} {η : ℝ}
  {v : Fin T.numArcs × Fin 2 → ℝ}

/-- The parameters of the closed-up motion that stand still: the rim and the closed halves
outside the disc. -/
def IsFixedParam (T : Tangle n m) (p : Fin (T.numArcs + T.numCircles + 1) × ℝ) : Prop :=
  p.1 = T.closureIndex none ∨
    ∃ i, p.1 = T.closureIndex (some (.inl i)) ∧ ¬ (0 < Int.fract p.2 ∧ Int.fract p.2 < 1 / 2)

/-- A fixed parameter has the same point, height and projected velocity at all times. -/
lemma IsFixedParam.eq_at (hG : G.IsStraight η v) {p : Fin (T.numArcs + T.numCircles + 1) × ℝ}
    (h : IsFixedParam T p) (τ σ : ℝ) :
    (closureFamily hG).plane p.1 (τ, p.2) = (closureFamily hG).plane p.1 (σ, p.2) ∧
      (closureFamily hG).height p.1 (τ, p.2) = (closureFamily hG).height p.1 (σ, p.2) ∧
      partialParam ((closureFamily hG).plane p.1) (τ, p.2) =
        partialParam ((closureFamily hG).plane p.1) (σ, p.2) := by
  rcases h with h | ⟨i, h, ht⟩
  · simp only [h, Equiv.symm_apply_apply]
    have hd : ∀ τ, HasDerivAt (fun x => G.closurePlane none (τ, x))
        (partialParam (G.closurePlane none) (τ, p.2)) p.2 := fun τ =>
      hasDerivAt_param ((hG.contDiff_closure none).1.differentiable (by simp) _)
    exact ⟨rfl, rfl, (hd τ).unique (hd σ)⟩
  · simp only [h, Equiv.symm_apply_apply]
    rcases fract_cases p.2 with ⟨b, hb⟩ | h' | h'
    · have e := fun τ => (hG.closure_eventuallyEq_seam i b τ p.2 hb).self_of_nhds
      refine ⟨(e τ).1.trans (e σ).1.symm, (e τ).2.trans (e σ).2.symm, ?_⟩
      rw [hG.partialParam_closure_seam i b τ p.2 hb, hG.partialParam_closure_seam i b σ p.2 hb]
    · exact absurd h' ht
    · refine ⟨?_, ?_, (G.partialParam_closure_lower i τ p.2 h').1.trans
        (G.partialParam_closure_lower i σ p.2 h').1.symm⟩
      · simp only [closurePlane, if_neg (not_le.2 h')]
      · simp only [closureHeight, if_neg (not_le.2 h')]

/-- A crossing that is not inner joins two fixed parameters. -/
lemma isFixedParam_of_mark_ne {hG : G.IsStraight η v} {τ : ℝ}
    {p q : Fin (T.numArcs + T.numCircles + 1) × ℝ} (hm : (closureFamily hG).IsMeeting τ p q)
    (hlt : (closureFamily hG).height q.1 (τ, q.2) < (closureFamily hG).height p.1 (τ, p.2))
    (hne : T.closureMarking η q ≠ .inner) : IsFixedParam T p ∧ IsFixedParam T q := by
  rcases meeting_cases hm with ⟨x, y, -, hy⟩ | ⟨⟨i, b, hp, -⟩, hq⟩ | ⟨hp, i, b, hq, hf⟩ |
    ⟨i, j, hp, hq, hi, hj⟩
  · exact absurd ((hy.exists_isInside.choose_spec.2.eventually_inner hG.pos hG.lt fun i hi =>
      hy.exists_isInside.choose_spec.2.mem_middle (hG := hG) hm.symm hi).self_of_nhds) hne
  · simp only [hp, hq, Equiv.symm_apply_apply] at hlt
    exact absurd (closureHeight_lt_rim (G := G) (.inl i) τ p.2) hlt.le.not_gt
  · exact ⟨.inl hp, .inr ⟨i, hq, fun h => by
      fin_cases b <;> simp [hf] at h⟩⟩
  · exact ⟨.inr ⟨i, hp, fun h => by linarith [h.2]⟩, .inr ⟨j, hq, fun h => by linarith [h.2]⟩⟩

/-- A crossing of one time that is not inner is one with the same sign at another. -/
lemma exists_crossing_transfer (hG : G.IsStraight η v) {τ σ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) {X Y : MarkedCode (TangleMark (n + m))}
    {vX : Fin X.diagram.numCrossings × Bool → Fin (T.numArcs + T.numCircles + 1) × ℝ}
    {vY : Fin Y.diagram.numCrossings × Bool → Fin (T.numArcs + T.numCircles + 1) × ℝ}
    (hlX : ((closureFamily hG).link hτ).IsCrossingList vX)
    (hlY : ((closureFamily hG).link hσ).IsCrossingList vY)
    (hsX : ∀ c, (X.diagram.isPositive c = true ↔ 0 < planeCross
      (deriv (((closureFamily hG).link hτ).shadow (vX (c, true)).1) (vX (c, true)).2)
      (deriv (((closureFamily hG).link hτ).shadow (vX (c, false)).1) (vX (c, false)).2)))
    (hsY : ∀ c, (Y.diagram.isPositive c = true ↔ 0 < planeCross
      (deriv (((closureFamily hG).link hσ).shadow (vY (c, true)).1) (vY (c, true)).2)
      (deriv (((closureFamily hG).link hσ).shadow (vY (c, false)).1) (vY (c, false)).2)))
    (hmX : ∀ c, X.mark c = T.closureMarking η (vX (c, false)))
    (hmY : ∀ c, Y.mark c = T.closureMarking η (vY (c, false)))
    {c : Fin X.diagram.numCrossings} (hc : X.mark c ≠ .inner) :
    ∃ d, SameParam (vY (d, false)) (vX (c, false)) ∧ Y.mark d ≠ .inner ∧
      Y.diagram.isPositive d = X.diagram.isPositive c := by
  set F := closureFamily hG
  have hlt := (CurveFamily.link_height_lt_iff (F := F) hτ (vX (c, false)) (vX (c, true))).1
    (hlX.height_lt c)
  have hm : F.IsMeeting τ (vX (c, true)) (vX (c, false)) :=
    ⟨(CurveFamily.link_shadow_eq_iff (F := F) hτ _ _).1 (hlX.shadow_eq c),
      fun hs => hlt.ne (CurveFamily.height_eq_of_sameParam (F := F) hs τ)⟩
  obtain ⟨hp, hq⟩ := isFixedParam_of_mark_ne hm hlt (hmX c ▸ hc)
  obtain ⟨ep, hzp, hdp⟩ := hp.eq_at hG σ τ
  obtain ⟨eq, hzq, hdq⟩ := hq.eq_at hG σ τ
  obtain ⟨d, hd₁, hd₂⟩ := hlY.exists_of_meet (vX (c, true)) (vX (c, false))
    ((CurveFamily.link_shadow_eq_iff (F := F) hσ _ _).2 (ep.trans (hm.1.trans eq.symm)))
    ((CurveFamily.link_height_lt_iff (F := F) hσ (vX (c, false)) (vX (c, true))).2
      (by rw [hzp, hzq]; exact hlt))
  refine ⟨d, hd₂, ?_, Bool.eq_iff_iff.2 ((hsY d).trans (Iff.trans ?_ (hsX c).symm))⟩
  · rw [hmY d, closureMarking_eq_of_sameParam hd₂]
    exact hmX c ▸ hc
  · rw [CurveFamily.deriv_link_shadow, CurveFamily.deriv_link_shadow,
      CurveFamily.deriv_link_shadow, CurveFamily.deriv_link_shadow,
      ← CurveFamily.partialParam_eq_of_sameParam (F := F) hd₁ σ,
      ← CurveFamily.partialParam_eq_of_sameParam (F := F) hd₂ σ, hdp, hdq]

/-- The signs of the crossings that are not inner add up to the same at all generic times. -/
theorem sum_sign_not_inner_eq (hG : G.IsStraight η v) {τ σ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) {X Y : MarkedCode (TangleMark (n + m))}
    (hX : X.IsProjectionOf ((closureFamily hG).link hτ) (T.closureMarking η))
    (hY : Y.IsProjectionOf ((closureFamily hG).link hσ) (T.closureMarking η))
    [DecidablePred fun c => X.mark c ≠ .inner] [DecidablePred fun c => Y.mark c ≠ .inner] :
    ∑ c ∈ univ.filter (fun c => X.mark c ≠ .inner), X.diagram.sign c =
      ∑ d ∈ univ.filter (fun d => Y.mark d ≠ .inner), Y.diagram.sign d := by
  obtain ⟨-, vX, hlX, -, -, hsX, hmX⟩ := hX
  obtain ⟨-, vY, hlY, -, -, hsY, hmY⟩ := hY
  choose f hf₁ hf₂ hf₃ using fun c (hc : X.mark c ≠ .inner) =>
    exists_crossing_transfer hG hτ hσ hlX hlY hsX hsY hmX hmY hc
  refine sum_bij (fun c hc => f c (mem_filter.1 hc).2) (fun c hc => by simp [hf₂])
    (fun c hc c' hc' e => ?_) (fun d hd => ?_) fun c hc => ?_
  · have e' := (hf₁ c (mem_filter.1 hc).2).symm.trans (e ▸ hf₁ c' (mem_filter.1 hc').2)
    exact (Prod.ext_iff.1 (hlX.eq_of_sameParam (c, false) (c', false) e')).1
  · obtain ⟨c, hc₁, hc₂, -⟩ := exists_crossing_transfer hG hσ hτ hlY hlX hsY hsX hmY hmX
      (mem_filter.1 hd).2
    refine ⟨c, by simp [hc₂], ?_⟩
    exact (Prod.ext_iff.1 (hlY.eq_of_sameParam (f c _, false) (d, false)
      ((hf₁ c hc₂).trans hc₁))).1
  · simp [LinkDiagram.sign, hf₃]

/-- The writhe of a code of the closed-up motion is that of the tangle and of the crossings that
are not inner. -/
theorem writhe_eq_add_sum_not_inner {X : MarkedCode (TangleMark (n + m))}
    {D : VirtualTangleDiagram (n + m)} (h : X.IsInnerPart D)
    [DecidablePred fun c => X.mark c ≠ .inner] :
    X.diagram.writhe = (∑ c, D.sign c) +
      ∑ c ∈ univ.filter (fun c => X.mark c ≠ .inner), X.diagram.sign c := by
  classical
  obtain ⟨ι, -, hinj, hmark, -, hsign, -⟩ := h
  rw [LinkDiagram.writhe, ← sum_filter_add_sum_filter_not univ fun c => X.mark c ≠ .inner,
    add_comm]
  congr 1
  rw [show Finset.univ.filter (fun c => ¬X.mark c ≠ .inner) = Finset.image ι Finset.univ by
      ext c; simpa using hmark c,
    sum_image fun a _ b _ e => hinj e]
  simp [LinkDiagram.sign, VirtualTangleDiagram.sign, hsign]

/-- At a generic time the framing numbers of the closed-up motion and twice its total linking
number add up to the writhe and the turns. -/
theorem IsFramed.exists_pushOffs (hW : G.IsFramed η W) (hG : G.IsStraight η v)
    (h₀ : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, frontProjection (deriv (fun x => G.curve c (0, x)) t) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {X : LinkDiagram}
    (hX : X.IsProjectionOf ((closureFamily hG).link hτ))
    (himm : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      frontProjection (deriv (fun x => G.curve c (squeezeTime τ, x)) t) ≠ 0)
    {F : ℤ} (hF : HasTurns (fun c x => G.curve c (squeezeTime τ, x))
      (fun c x => W c (squeezeTime τ, x)) F) :
    ∃ k : Option T.Component → ℤ,
      (∀ q, HasPushOffLinking (((closureFamily hG).link hτ).curve (T.closureIndex q))
        (fun t => G.closureField W q (τ, t)) (k q)) ∧
      ∑ q, k q + 2 * ((closureFamily hG).link hτ).totalLinkingNumber = X.writhe + F := by
  classical
  obtain ⟨V⟩ := hX.nonempty_visits
  set L := (closureFamily hG).link hτ
  have hγ : ∀ q, IsShadowImmersed (L.curve (T.closureIndex q)) := fun q =>
    Link.isShadowImmersed V.generic.immersed _
  choose t₀ ht₀ using fun q => V.generic.exists_simple_parameter (T.closureIndex q)
  choose K hK₀ hK using fun q => (hγ q).exists_hasPushOffLinking_winding
    (fun s t e => (L.eq_imp _ _ s t e).2) (t₀ := t₀ q)
    fun s e0 e1 => ht₀ q s (by simp [Link.shadow, e0, e1])
  obtain ⟨f, hf, rfl⟩ := hF
  have hwind : ∀ q, HasLogShift (fun t => shadowNormalCoord
      (deriv (L.curve (T.closureIndex q)) t) (G.closureField W q (τ, t))) (q.elim 0 f) := by
    rintro (_ | c)
    · refine hasLogShift_of_mem_slitPlane (continuous_shadowNormalCoord.comp
        ((hγ none).contDiff_deriv.continuous.prodMk continuous_const)) (fun t => ?_) fun t => ?_
      · exact congrArg₂ shadowNormalCoord ((hγ none).periodic_deriv t) rfl
      · refine Complex.mem_slitPlane_iff.2 (.inr ?_)
        simp [closureField, ((hγ none).sq_pos t).ne']
    · exact hW.hasLogShift_closureField hG h₀ hτ himm hγ (hf c)
  refine ⟨fun q => K q + q.elim 0 f, fun q => hK q _ (hW.isFraming_closureField hG h₀ hτ q) _
    (hwind q), ?_⟩
  have hsum : ∑ q, K q = ∑ i, ∑ c, if (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = i
      then X.sign c else 0 := Fintype.sum_equiv T.closureIndex _ _ fun q =>
    ((L.blackboard V.generic.immersed).framingNumber_eq_of_hasPushOffLinking _ (hK₀ q)).symm.trans
      (V.framingNumber_blackboard _)
  rw [sum_add_distrib, hsum, Fintype.sum_option (f := fun q : Option T.Component => q.elim 0 f),
    V.writhe_eq]
  simp only [Option.elim_none, Option.elim_some, zero_add]
  ring

/-- Along a framed straight motion between generic tangles the turns plus the writhe stay. -/
theorem IsFramed.turns_add_writhe_eq (hW : G.IsFramed η W) (hG : G.IsStraight η v)
    {D D' : VirtualTangleDiagram (n + m)}
    (hD : D.IsProjectionOf (G.member (u := 0) ⟨le_rfl, zero_le_one⟩))
    (hD' : D'.IsProjectionOf (G.member (u := 1) ⟨zero_le_one, le_rfl⟩)) {F F' : ℤ}
    (hF : HasTurns (fun c x => G.curve c (0, x)) (fun c x => W c (0, x)) F)
    (hF' : HasTurns (fun c x => G.curve c (1, x)) (fun c x => W c (1, x)) F') :
    F + ∑ c, D.sign c = F' + ∑ c, D'.sign c := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg₀ : T.IsGenericOff (fun c t => G.curve c (0, t)) fun _ => ∅ :=
    (G.isGeneric_member_iff h0).1 hD.1
  have him₀ : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      frontProjection (deriv (fun x => G.curve c (0, x)) t) ≠ 0 :=
    fun c t ht => hg₀.immersed c t ht (Set.notMem_empty t)
  have him₁ : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      frontProjection (deriv (fun x => G.curve c (1, x)) t) ≠ 0 :=
    fun c t ht => ((G.isGeneric_member_iff h1).1 hD'.1).immersed c t ht (Set.notMem_empty t)
  have hend : ∀ {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1),
      squeezeTime τ = u → ∀ {Q : VirtualTangleDiagram (n + m)}, Q.IsProjectionOf (G.member hu) →
      ∃ X : MarkedCode (TangleMark (n + m)),
        X.IsProjectionOf ((closureFamily hG).link hτ) (T.closureMarking η) ∧ X.IsInnerPart Q := by
    rintro τ u hτ hu rfl Q hQ
    obtain ⟨B, hB⟩ := ((IsStraight.isGeneric_link_iff hG hg₀ hτ).2 hQ.1).exists_isProjectionOf
    obtain ⟨X, -, hX⟩ := MarkedCode.exists_isProjectionOf hB (T.closureMarking η)
    exact ⟨X, hX, hQ.isInnerPart (IsStraight.isClosedUp_closure hG hτ) hX⟩
  obtain ⟨X, hX, hXD⟩ := hend h0 h0 squeezeTime_zero hD
  obtain ⟨Y, hY, hYD⟩ := hend h1 h1 squeezeTime_one hD'
  obtain ⟨k, hk, hsk⟩ := hW.exists_pushOffs hG him₀ h0 hX.1 (by simpa using him₀)
    (by simpa using hF)
  obtain ⟨k', hk', hsk'⟩ := hW.exists_pushOffs hG him₀ h1 hY.1 (by simpa using him₁)
    (by simpa using hF')
  have hkk : ∀ q, k' q = k q := fun q => by
    let Γ : ℝ → ℝ → E := fun u t => !₂[(G.closurePlane q (squeezeTime u, t)).1,
      (G.closurePlane q (squeezeTime u, t)).2, G.closureHeight q (squeezeTime u, t)]
    have hΓe : ∀ {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ), squeezeTime u = τ →
        Γ u = ((closureFamily hG).link hτ).curve (T.closureIndex q) := by
      rintro τ hτ u rfl
      funext t
      simp [Γ, CurveFamily.link]
    have hsq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (squeezeTime p.1, p.2) :=
      (contDiff_squeezeTime.comp contDiff_fst).prodMk contDiff_snd
    have hΓ : ContDiff ℝ ∞ (Function.uncurry Γ) := by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j
      exacts [((hG.contDiff_closure q).1.comp hsq).fst, ((hG.contDiff_closure q).1.comp hsq).snd,
        (hG.contDiff_closure q).2.comp hsq]
    have hu := fun u => hΓe (squeezeTime_mem u) u rfl
    have h := HasPushOffLinking.of_family (Γ := Γ)
      (W := fun u t => G.closureField W q (squeezeTime u, t)) hΓ
      ((hW.contDiff_closureField hG.pos (by linarith [hG.lt]) q).comp hsq)
      (fun u => by rw [hu u]; exact Link.periodic _ _)
      (fun u => by rw [hu u]; exact fun s t e => (Link.eq_imp _ _ _ s t e).2)
      (fun u => by rw [hu u]; exact fun t => Link.deriv_ne_zero _ _ t)
      (fun u => by rw [hu u]; exact hW.isFraming_closureField hG him₀ _ q) (k := k q)
      (by rw [hΓe h0 0 squeezeTime_zero]; simpa using hk q)
    rw [hΓe h1 1 squeezeTime_one] at h
    simp only [squeezeTime_one] at h
    obtain ⟨ε, hε, hε'⟩ := ((hk' q).and h).exists
    exact_mod_cast hε.symm.trans hε'
  have hlk := ((closureFamily hG).isIsotopic_link h0 h1).totalLinkingNumber_eq
  rw [sum_congr rfl fun q _ => hkk q] at hsk'
  rw [← hlk, hsk, writhe_eq_add_sum_not_inner hXD, writhe_eq_add_sum_not_inner hYD,
    sum_sign_not_inner_eq hG h0 h1 hX hY] at hsk'
  linarith

end Tangle.Motion

end Canon

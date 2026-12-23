import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.BigonDrawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MoveEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings

/-!
# A tangency of a fine surface as a second Reidemeister move

A moving link with a tangency over a disc, resting outside it, makes a second Reidemeister move
over the disc, forwards or backwards. So the time of a tangency of the slices of a fine surface
has an event move.

## Main results

* `CurveFamily.IsTangencyAt.exists_isDrawnOver`;
* `LinkCobordism.IsFine.hasEventMove_of_isTangencyAt`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open LinkHomology

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ} {a b : Fin F.numComponents × ℝ}

/-- A meeting at the time of a tangency with vanishing cross product is at its place. -/
theorem IsTangencyAt.plane_eq_of_cross_eq_zero (h : F.IsTangencyAt τ₀ a b)
    {p q : Fin F.numComponents × ℝ} (hpq : F.IsMeeting τ₀ p q) (hx : F.cross τ₀ p q = 0) :
    F.plane p.1 (τ₀, p.2) = F.plane a.1 (τ₀, a.2) := by
  rcases h.sameParam p q hpq hx with ⟨hp, -⟩ | ⟨hp, -⟩
  · exact plane_eq_of_sameParam hp τ₀
  · exact (plane_eq_of_sameParam hp τ₀).trans h.isMeeting.1.symm

/-- A moving link with a tangency over an open set, whose two strands then leave its closure in
disjoint windows about the tangency, whose other meetings lie outside the closure and which rests
outside, makes a second Reidemeister move over the set, forwards or backwards. -/
theorem IsTangencyAt.exists_isDrawnOver (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (h : F.IsTangencyAt τ₀ a b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hx : F.plane a.1 (τ₀, a.2) ∈ U)
    (hfar : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ F.plane a.1 (τ₀, a.2) →
      F.plane p.1 (τ₀, p.2) ∉ closure U)
    (hleave : ∃ ρ > 0, ρ ≤ 1 / 4 ∧ (∀ d, |d| ≤ 2 * ρ → ¬ SameParam (a.1, a.2 + d) b) ∧
      ∀ k : Bool, ∀ d, |d| = ρ →
        F.plane (cond k a b).1 (τ₀, (cond k a b).2 + d) ∉ closure U)
    (hout : ∀ i, ∃ t, F.plane i (τ₀, t) ∉ closure U)
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).image \ cylinderOver U =
      (F.link (Ioo_subset_Icc_self hτ₀)).image \ cylinderOver U) :
    ∀ δ > 0, ∃ (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
      (D D' : LinkDiagram) (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs')),
      τ₀ - δ < s ∧ s < τ₀ ∧ τ₀ < s' ∧ s' < τ₀ + δ ∧
        ((∃ M : ReidemeisterTwoData D D', (ReidemeisterMove.two M).IsDrawnOver V V' U) ∨
          ∃ M : ReidemeisterTwoData D' D, (ReidemeisterMove.two M).IsDrawnOver V' V U) := by
  intro δ hδ
  have hI := Ioo_subset_Icc_self hτ₀
  have hb : F.plane b.1 (τ₀, b.2) ∈ U := h.isMeeting.1 ▸ hx
  -- windows on the two strands whose projections stay over `U`
  obtain ⟨ρ₁, hρ₁, hρU⟩ := Metric.eventually_nhds_iff.1
    ((F.contDiff_plane a.1).continuous.continuousAt.eventually (hU.mem_nhds hx))
  obtain ⟨ρ₂, hρ₂, hρU'⟩ := Metric.eventually_nhds_iff.1
    ((F.contDiff_plane b.1).continuous.continuousAt.eventually (hU.mem_nhds hb))
  obtain ⟨ρ₀, hρ₀, hρ₀', hsep, hend⟩ := hleave
  set ρ := min (min ρ₁ ρ₂) ρ₀ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) hρ₀
  have hends : ∀ᶠ τ in 𝓝 τ₀, ∀ k neg : Bool,
      F.plane (cond k a b).1 (τ, (cond k a b).2 + cond neg (-ρ₀) ρ₀) ∉ closure U := by
    refine eventually_all.2 fun k => eventually_all.2 fun neg =>
      ((F.contDiff_plane (cond k a b).1).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hend k _ ?_))
    cases neg <;> simp [abs_of_pos hρ₀]
  obtain ⟨C, _, P, κ, β, htrack, hκ, hinjP, hne, hlist, hlists⟩ := h.exists_lists hτ₀ (half_pos hρ)
  have hmeet : ∀ c, F.IsMeeting τ₀ (P τ₀ (c, true)) (P τ₀ (c, false)) := fun c =>
    ⟨(htrack.meet c).self_of_nhds, fun hs => by simpa using hinjP _ _ hs⟩
  have hPout : ∀ c, F.plane (P τ₀ (c, true)).1 (τ₀, (P τ₀ (c, true)).2) ∉ closure U := fun c =>
    hfar _ _ (hmeet c) fun e => (hne (c, true)).2
      (h.noTriple a b (P τ₀ (c, true)) h.isMeeting ⟨e.symm, (hne (c, true)).1⟩)
  choose w hw using hout
  have hplace : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ∉ closure U →
      ∃ c, F.plane p.1 (τ₀, p.2) = F.plane (P τ₀ (c, true)).1 (τ₀, (P τ₀ (c, true)).2) :=
    fun p q hpq hp => by
      obtain ⟨⟨c, β'⟩, hz⟩ := hlist p q hpq fun h0 =>
        hp (subset_closure (h.plane_eq_of_cross_eq_zero hpq h0 ▸ hx))
      refine ⟨c, (plane_eq_of_sameParam hz τ₀).trans ?_⟩
      cases β'
      exacts [(hmeet c).1.symm, rfl]
  obtain ⟨η, hη, hG⟩ := Metric.eventually_nhds_iff_ball.1 (htrack.eventually_crossing.and
    (htrack.eventually_floor_eq.and (hlists.and (hrest.and
      ((eventually_all.2 fun c => htrack.eventually_plane_eq_of_resting isClosed_closure
          subset_closure hrest hplace (hPout c)).and
        ((eventually_all.2 fun i => eventually_exists_curve_eq_of_resting hrest
            fun hc => hw i (subset_closure hc)).and
          (hends.and ((isOpen_Ioo.eventually_mem hτ₀ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1).and
            (Metric.ball_mem_nhds τ₀ hρ)))))))))
  set ε := min η δ / 2
  have hεpos : 0 < ε := by positivity
  have hεη : ε < η ∧ ε < δ := by
    have h₀ : 0 < min η δ := by positivity
    have h₁ := min_le_left η δ
    have h₂ := min_le_right η δ
    constructor <;> simp only [ε] <;> linarith
  have hball : ∀ t, |t - τ₀| = ε → t ∈ Metric.ball τ₀ η := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, ht]
    exact hεη.1
  -- the time without the two crossings and the time with them
  have key : ∀ σ τ, |σ - τ₀| = ε → |τ - τ₀| = ε → 0 < κ * (σ - τ₀) → κ * (τ - τ₀) < 0 →
      ∃ (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (D D' : LinkDiagram)
        (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
        (M : ReidemeisterTwoData D D'), (ReidemeisterMove.two M).IsDrawnOver V V' U := by
    intro σ τ hσε hτε hσside hτside
    obtain ⟨hcrσ, hflσ, hlσ, hreσ, hplσ, houtσ, -, hσI, -⟩ := hG σ (hball σ hσε)
    obtain ⟨hcrτ, hflτ, hlτ, hreτ, hplτ, houtτ, hendτ, hτI, hτρ⟩ := hG τ (hball τ hτε)
    have hσ' := Ioo_subset_Icc_self hσI
    have hτ' := Ioo_subset_Icc_self hτI
    obtain ⟨hgσ, hPσ, -⟩ := hlσ hσ'
    obtain ⟨hgτ, -, htwo⟩ := hlτ hτ'
    obtain ⟨Q, hQ, hQl, hnear, hlt, -, hopp, hnext⟩ := htwo hτside
    refine ⟨hσ', hτ', exists_two_isDrawnOver hσ' hτ' (hgσ fun e => by simp [e] at hσside)
      (hgτ fun e => by simp [e] at hτside) (hPσ hσside) hQl
      (fun y => by rw [show Q (Prod.map .inl id y) = P τ y from hQ y.1 y.2, htrack.comp τ,
        htrack.comp σ])
      (fun y z hyz hne => by
        rw [show Q (Prod.map .inl id y) = P τ y from hQ y.1 y.2,
          show Q (Prod.map .inl id z) = P τ z from hQ z.1 z.2]
        exact htrack.floor_eq hinjP hflσ hflτ hyz hne)
      (fun c => by
        rw [hQ, hQ]
        exact pos_iff_pos_of_mul_pos (hcrσ c).2.2 (hcrτ c).2.2)
      (fun c => by
        rw [hQ, hplσ c hσ', hplτ c hτ']
        exact ⟨rfl, hPout c⟩)
      (fun β' => (hnear true β').1.trans (hnear false β').1.symm) hlt hopp hnext
      (fun β' t ht => ?_) (fun k β' => ?_) ((hreσ hσ').trans (hreτ hτ').symm) fun i => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hnear false β'
      obtain ⟨-, h₂'⟩ := hnear true β'
      rw [h₁]
      set z := cond (β' == β) a b with hz
      have ht' : |t - z.2| ≤ ρ / 2 := by
        rw [abs_le] at h₂ h₂' ⊢
        obtain ⟨hl, hu⟩ := ht
        constructor
        · linarith [le_min (show z.2 - ρ / 2 ≤ _ by linarith : z.2 - ρ / 2 ≤ (Q (.inr false, β')).2)
            (show z.2 - ρ / 2 ≤ (Q (.inr true, β')).2 by linarith)]
        · linarith [max_le (show (Q (.inr false, β')).2 ≤ z.2 + ρ / 2 by linarith)
            (show (Q (.inr true, β')).2 ≤ z.2 + ρ / 2 by linarith)]
      have hd : ∀ r, ρ ≤ r → dist (τ, t) (τ₀, z.2) < r := fun r hr => by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨lt_of_lt_of_le (Real.dist_eq τ τ₀ ▸ hτρ) hr, by linarith⟩
      cases hb' : β' == β <;> rw [hb'] at hz <;> simp only [cond_true, cond_false] at hz <;>
        rw [hz] at hd ⊢
      exacts [hρU' (hd _ ((min_le_left _ _).trans (min_le_right _ _))),
        hρU (hd _ ((min_le_left _ _).trans (min_le_left _ _)))]
    · set z := cond (β' == β) a b with hz
      obtain ⟨h₁, h₂⟩ := hnear k β'
      obtain ⟨-, h₂'⟩ := hnear (!k) β'
      rw [← hz] at h₁ h₂ h₂'
      rw [abs_le] at h₂ h₂'
      have hρle : ρ ≤ ρ₀ := min_le_right _ _
      set s := (Q (.inr k, β')).2
      set s' := (Q (.inr (!k), β')).2
      have hne' : s ≠ s' := fun e => by
        have := hQl.eq_of_sameParam (.inr k, β') (.inr (!k), β')
          ⟨h₁.trans (hnear (!k) β').1.symm, 0, by simp [s, s'] at e ⊢; linarith⟩
        simp at this
      obtain ⟨w, hw, hdir⟩ : ∃ w, w = z.2 + cond (decide (s < s')) (-ρ₀) ρ₀ ∧
          (s < w ↔ s' < s) := by
        refine ⟨_, rfl, ?_⟩
        rcases lt_or_gt_of_ne hne' with h | h <;> simp [h, h.not_gt] <;> linarith
      have hsw : ∀ u ∈ uIoo s w, |u - z.2| ≤ ρ₀ ∧ ((u < s ∧ s < s') ∨ (s' < s ∧ s < u)) :=
        fun u hu => by
        rcases lt_or_gt_of_ne hne' with h | h <;> simp [h, h.not_gt] at hw <;>
          subst hw <;> [rw [uIoo_of_gt (by linarith)] at hu; rw [uIoo_of_lt (by linarith)] at hu]
        exacts [⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, .inl ⟨hu.2, h⟩⟩,
          ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, .inr ⟨h, hu.1⟩⟩]
      refine ⟨w, fun e => ?_, hdir, ?_, fun u hu y hy => ?_⟩
      · rcases lt_or_gt_of_ne hne' with h | h <;> simp [h, h.not_gt, ← e] at hw <;> linarith
      · rw [h₁, hw, hz]
        exact hendτ _ _
      obtain ⟨hu', hord⟩ := hsw u hu
      rw [abs_le] at hu'
      rw [plane_eq_of_sameParam hy τ]
      rw [h₁] at hy
      obtain ⟨d | j, β''⟩ := y
      · have hd : F.plane (P τ (d, β'')).1 (τ, (P τ (d, β'')).2) =
            F.plane (P τ (d, true)).1 (τ, (P τ (d, true)).2) := by
          cases β''
          exacts [((hcrτ d).1).symm, rfl]
        rw [hQ, hd, hplτ d hτ']
        exact hPout d
      · obtain ⟨hj₁, hj₂⟩ := hnear j β''
        obtain ⟨hyc, n, hn⟩ := hy
        rw [abs_le] at hj₂
        simp only at hyc hn
        rcases eq_or_ne β'' β' with rfl | hβ
        · rw [← hz] at hj₂
          have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by
            rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one, abs_lt]
            constructor <;> linarith)
          subst hn0
          rcases Bool.eq_or_eq_not j k with rfl | rfl <;>
            simp only [Int.cast_zero, add_zero] at hn <;> rcases hord with h | h <;>
            simp only [s, s'] at h <;> linarith [h.1, h.2]
        · -- the other strand is too far round
          obtain rfl : β'' = !β' := Bool.eq_not.2 hβ
          set z' := cond ((!β') == β) a b with hz'
          rw [hj₁] at hyc
          have hzz : (z = a ∧ z' = b) ∨ (z = b ∧ z' = a) := by
            rw [hz, hz']
            cases β' <;> cases β <;> simp
          rcases hzz with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at hu' hyc <;> rw [e'] at hj₂ hyc
          · refine absurd ?_ (hsep (u - a.2 - ((Q (.inr j, !β')).2 - b.2))
              (abs_le.2 ⟨by linarith, by linarith⟩))
            exact ⟨hyc.symm, -n, by simp; linarith⟩
          · refine absurd ?_ (hsep ((Q (.inr j, !β')).2 - a.2 - (u - b.2))
              (abs_le.2 ⟨by linarith, by linarith⟩))
            exact ⟨hyc, n, by simp; linarith⟩
    · obtain ⟨t, ht⟩ := houtσ i hσ'
      obtain ⟨t', ht'⟩ := houtτ i hτ'
      have hU' : (F.link hI).shadow i (w i) ∉ U := by
        rw [congrFun (link_shadow hI i) (w i)]
        exact fun hc => hw i (subset_closure hc)
      simp only [Link.shadow] at hU' ⊢
      exact ⟨t, t', by rwa [ht], by rwa [ht'], ht.trans ht'.symm⟩
  have hminus : |τ₀ - ε - τ₀| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hεpos]
  have hplus : |τ₀ + ε - τ₀| = ε := by rw [add_sub_cancel_left, abs_of_pos hεpos]
  rcases lt_or_gt_of_ne hκ with hκ' | hκ'
  · obtain ⟨hs, hs', D, D', V, V', M, hM⟩ := key (τ₀ - ε) (τ₀ + ε) hminus hplus
      (by nlinarith) (by nlinarith)
    exact ⟨_, _, hs, hs', D, D', V, V', by linarith, by linarith, by linarith, by linarith,
      .inl ⟨M, hM⟩⟩
  · obtain ⟨hs', hs, D', D, V', V, M, hM⟩ := key (τ₀ + ε) (τ₀ - ε) hplus hminus
      (by nlinarith) (by nlinarith)
    exact ⟨_, _, hs, hs', D, D', V, V', by linarith, by linarith, by linarith, by linarith,
      .inr ⟨M, hM⟩⟩

end CurveFamily

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- The time of a tangency of the slices of a fine surface has an event move. -/
theorem IsFine.hasEventMove_of_isTangencyAt (hT : T.IsFine) {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht : a + s₀ * (b - a) ∈ Ioo (0 : ℝ) 1) {x y : Fin F.numComponents × ℝ}
    (h : F.IsTangencyAt s₀ x y) : T.HasEventMove (a + s₀ * (b - a)) := by
  have hI := Ioo_subset_Icc_self hs₀
  set x₀ := F.plane x.1 (s₀, x.2) with hx₀
  have hsh : ∀ i u, (F.link hI).shadow i u = F.plane i (s₀, u) := fun i u =>
    congrFun (CurveFamily.link_shadow hI i) u
  have hgen : T.IsGenericOver (a + s₀ * (b - a)) {x₀}ᶜ := by
    refine (hF.2 s₀ hI).isGenericOver
      (fun i u _ => (CurveFamily.deriv_link_shadow hI i u).symm ▸ h.immersed i u)
      (fun p q hne he hx h0 => ?_) fun p q r hq hr _ => ?_
    · rw [hsh] at hx
      exact hx (h.plane_eq_of_cross_eq_zero
        ⟨(CurveFamily.link_shadow_eq_iff hI p q).1 he, hne⟩
        ((CurveFamily.planeCross_link hI p q).symm.trans h0))
    · by_contra hcon
      rw [not_or, not_or] at hcon
      exact hcon.2.2 (h.noTriple p q r ⟨(CurveFamily.link_shadow_eq_iff hI p q).1 hq, hcon.1⟩
        ⟨(CurveFamily.link_shadow_eq_iff hI p r).1 hr, hcon.2.1⟩)
  have hout : ∀ i, ∃ u, F.plane i (s₀, u) ≠ x₀ := fun i => by
    by_contra! hall
    exact h.immersed i 0 ((F.hasDerivAt_plane i s₀ 0).unique (by
      simpa only [hall] using hasDerivAt_const (0 : ℝ) x₀))
  refine hT.hasEventMove_of_moves hF hs₀ ht x₀ hgen hout ?_
  choose u hu using hout
  -- windows about the tangency, and small discs which their ends avoid
  obtain ⟨ρ, hρ, hρ4, hsep⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧
      ∀ d, |d| ≤ 2 * ρ → ¬ SameParam (x.1, x.2 + d) y := by
    by_cases e : x.1 = y.1
    · have hg : 0 < |(y.2 - x.2) - round (y.2 - x.2)| := abs_pos.2 fun e₀ =>
        h.isMeeting.2 ⟨e, round (y.2 - x.2), by linarith⟩
      refine ⟨min (1 / 4) (|(y.2 - x.2) - round (y.2 - x.2)| / 3), lt_min (by norm_num)
        (div_pos hg three_pos), min_le_left _ _, fun d hd ⟨_, k, hk⟩ => ?_⟩
      simp only at hk
      have hk' := round_le (y.2 - x.2) k
      rw [show y.2 - x.2 - (k : ℝ) = d by linarith] at hk'
      linarith [min_le_right (1 / 4) (|(y.2 - x.2) - round (y.2 - x.2)| / 3)]
    · exact ⟨1 / 4, by norm_num, le_rfl, fun d _ hd => e hd.1⟩
  have hends : ∀ (k : Bool) (d : ℝ), |d| = ρ →
      F.plane (cond k x y).1 (s₀, (cond k x y).2 + d) ≠ x₀ := fun k d hd he => by
    have hne : ∀ z : Fin F.numComponents × ℝ, ¬ SameParam z (z.1, z.2 + d) := by
      rintro z ⟨-, n, hn⟩
      have hd' : d = n := by simpa using hn
      obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by
        rw [← Int.cast_lt (R := ℝ), Int.cast_abs, ← hd', Int.cast_one]
        linarith)
      simp [hd'] at hd
      linarith
    cases k <;> simp only [cond_true, cond_false] at he
    · -- the far end on the second strand
      obtain ⟨e, m, hm⟩ := h.noTriple x y (y.1, y.2 + d) h.isMeeting
        ⟨he.symm, fun hs => hsep (-d) (by rw [abs_neg]; linarith) (by
          obtain ⟨e, m, hm⟩ := hs
          exact ⟨e, m, by simp at hm ⊢; linarith⟩)⟩
      exact hne y ⟨e, m, hm⟩
    · obtain ⟨e, m, hm⟩ := h.noTriple x y (x.1, x.2 + d) h.isMeeting ⟨he.symm, hne x⟩
      exact hsep d (by linarith) ⟨e.symm, -m, by simp at hm ⊢; linarith⟩
  obtain ⟨C, _, P, -, -, -, -, -, hne, hlist, -⟩ := h.exists_lists hs₀ one_pos
  have hplaces : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, F.plane (P s₀ z).1 (s₀, (P s₀ z).2) ≠ x₀ →
      F.plane (P s₀ z).1 (s₀, (P s₀ z).2) ∉ closure (openRoundDisc x₀ r) :=
    eventually_all.2 fun z =>
      eventually_imp_distrib_left.2 fun hne' =>
        (eventually_notMem_roundDisc hne').mono fun r h hc =>
          h (closure_openRoundDisc_subset x₀ r hc)
  have hendsfar : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k neg : Bool,
      F.plane (cond k x y).1 (s₀, (cond k x y).2 + cond neg (-ρ) ρ) ∉
        closure (openRoundDisc x₀ r) :=
    eventually_all.2 fun k => eventually_all.2 fun neg => (eventually_notMem_roundDisc
      (hends k _ (by cases neg <;> simp [abs_of_pos hρ]))).mono fun r h hc =>
        h (closure_openRoundDisc_subset x₀ r hc)
  filter_upwards [hplaces, hendsfar,
    eventually_all.2 fun i => (eventually_notMem_roundDisc (hu i)).mono fun r h hc =>
      h (closure_openRoundDisc_subset x₀ r hc),
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)]
    with r hfar hfar' hu' (hr : 0 < r) e he he' hsnd hfix hrest
  have hmem : ∀ ρ, 0 < ρ → x₀ ∈ openRoundDisc x₀ ρ := fun ρ hρ => by
    show (x₀.1 - x₀.1) ^ 2 + (x₀.2 - x₀.2) ^ 2 < ρ ^ 2
    simpa using pow_pos hρ 2
  have hW : IsOpen (openRoundDisc x₀ (r / 2)) := isOpen_lt (by fun_prop) continuous_const
  have happly := fun (i : Fin F.numComponents) (v : ℝ) =>
    (F.image_apply_eq he he' hsnd hfix i (q := (s₀, v)) (Or.inl rfl)).1
  intro δ hδ
  refine Exists.imp ?_ ((h.image he he' hsnd hW hfix (hmem _ (half_pos hr))).exists_isDrawnOver hs₀
    (U := openRoundDisc x₀ r) (isOpen_lt (by fun_prop) continuous_const) ?_
    (fun (p q : Fin F.numComponents × ℝ) hpq hne' => ?_)
    ⟨ρ, hρ, hρ4, hsep, fun k d hd => ?_⟩
    (fun (i : Fin F.numComponents) => ⟨u i, ?_⟩) ?_ δ hδ)
  · rintro _ ⟨s', hs, hs', D, D', V, V', h₁, h₂, h₃, h₄, hm⟩
    exact ⟨s', hs, hs', D, D', V, V', h₁, h₂, h₃, h₄,
      hm.imp (fun ⟨M, hM⟩ => ⟨_, hM⟩) fun ⟨M, hM⟩ => ⟨_, hM⟩⟩
  · rw [happly]
    exact hmem r hr
  · have hpq' := (F.isMeeting_image he he' hsnd hfix p q).1 hpq
    rw [happly, happly] at hne'
    rw [happly]
    obtain ⟨z, hz⟩ := hlist p q hpq' fun h0 => hne' (h.plane_eq_of_cross_eq_zero hpq' h0)
    rw [CurveFamily.plane_eq_of_sameParam hz s₀] at hne' ⊢
    exact hfar z hne'
  · rcases (abs_eq hρ.le).1 hd with rfl | rfl
    exacts [(happly (cond k x y).1 _).symm ▸ hfar' k false,
      (happly (cond k x y).1 _).symm ▸ hfar' k true]
  · exact (happly i (u i)).symm ▸ hu' i
  · have h₀ := hrest.self_of_nhds hI
    exact hrest.mono fun s hs hsI => (hs hsI).trans h₀.symm

end LinkCobordism

end Canon

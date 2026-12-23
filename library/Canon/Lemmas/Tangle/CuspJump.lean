/-
Passing a cusp event changes the blackboard number of the component of the cusp by the sign of
the crossing of the curl that is born or dies there.
-/
import Canon.Lemmas.Tangle.CrossingSign
import Canon.Lemmas.Tangle.CuspDepth
import Canon.Lemmas.Tangle.CuspNear
import Canon.Lemmas.Tangle.DepthJump
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.HeightDefects
import Canon.Lemmas.Tangle.MorseLevel

/-!
# The blackboard number across a cusp

At a cusp event of a smooth family of tangles a curl of one component is born or dies. The
blackboard number of that component, the framing number or self-linking number of its blackboard
framing, differs on the two sides of the event by the sign of the crossing of the curl.

The proof follows the linking integral `TangleB.depthLinking` of the component with its copy
pushed towards the viewer by a fixed small depth `h₀`, chosen so that at the time of the event
no point of the component lies in front of another one at a depth of at most `h₀`
(`TangleB.IsCuspEvent.exists_noPairAt_window`). This integral does not change through the event
(`TangleB.depthLinking_eq_of_forall_noPairAt`). At a time near the event the only pairs of points
of the component at a depth of at most `h₀` are over the window round the cusp: if the window
has no double point, the integral at `h₀` is the blackboard number
(`TangleB.boardNumber_eq_depthLinking`); if it has one crossing, of depth `d < h₀`, the
blackboard number is the integral at the depth `d / 2`, which exceeds the integral at `h₀` by
the sign of the crossing (`TangleB.depthLinking_sub_eq`, `TangleB.IsCross.exists_front_back`).

## Main result

* `TangleB.IsCuspEvent.exists_boardNumber_eq`: the blackboard number of the component of a cusp
  at the times near the event, in terms of the double points of a small window round the cusp.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- **The blackboard number across a cusp.** At a cusp event of a smooth family there is an
integer `b` such that in every small window round the cusp and for all times close to the event
at which the family is in Morse position: if the window contains no double point of the diagram,
the blackboard number of the component of the cusp is `b`; if its only double point is a
crossing of the kind `(p, s, t)`, the blackboard number is `b + 1` when `p ↔ s = t` and `b - 1`
otherwise, that is, `b` plus the sign of the crossing. -/
theorem IsCuspEvent.exists_boardNumber_eq {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} (hd : HasNondegenerateDefects G e) {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    (h : IsCuspEvent G e κ t₀) :
    ∃ b : ℤ, ∃ ε > 0, ∀ x₀ x₁ : ℝ, (projCurve G κ e t₀).1 - ε < x₀ → x₀ < (projCurve G κ e t₀).1 →
      (projCurve G κ e t₀).1 < x₁ → x₁ < (projCurve G κ e t₀).1 + ε →
      ∃ δ > 0, ∀ a' b' : ℝ, (projCurve G κ e t₀).2 - δ < a' → a' < (projCurve G κ e t₀).2 →
        (projCurve G κ e t₀).2 < b' → b' < (projCurve G κ e t₀).2 + δ →
        ∀ᶠ u in 𝓝[≠] e, IsMorseAt G u →
          ((∀ j ∈ (G u).jets, ∀ j' ∈ (G u).jets, proj j.1 = proj j'.1 → x₀ < j.1.1 →
              j.1.1 < x₁ → j.1.2.2 ∈ Icc a' b' → j.1 = j'.1) → boardNumber (G u) κ = b) ∧
          ∀ (q : ℝ × ℝ) (p s t : Bool), x₀ < q.1 → q.1 < x₁ → a' < q.2 → q.2 < b' →
            (G u).IsCross q p s t →
            (∀ j ∈ (G u).jets, ∀ j' ∈ (G u).jets, proj j.1 = proj j'.1 → x₀ < j.1.1 →
              j.1.1 < x₁ → j.1.2.2 ∈ Icc a' b' → j.1 ≠ j'.1 → proj j.1 = q) →
            boardNumber (G u) κ = b + if (p = true ↔ s = t) then 1 else -1 := by
  obtain ⟨h₀, hh₀, hnoE, hloc⟩ := h.exists_noPairAt_window hG hd
  obtain ⟨k, hk⟩ := exists_int_depthLinking (G e) hh₀ (hnoE h₀ ⟨hh₀, le_rfl⟩)
  have hγc : Continuous fun p : ℝ × ℝ => familyCurve G κ p.1 p.2 :=
    (hG.contDiff_familyCurve κ).continuous
  have hy : ∀ (v : ℝ × ℝ × ℝ) (ε : ℝ), (v + ε • ((0, -1, 0) : ℝ × ℝ × ℝ)).2.1 = v.2.1 - ε := by
    intro v ε
    simp [sub_eq_add_neg]
  have hpr : ∀ (v : ℝ × ℝ × ℝ) (ε : ℝ), proj (v + ε • ((0, -1, 0) : ℝ × ℝ × ℝ)) = proj v := by
    intro v ε
    simp [proj]
  -- two points of the component near the cusp are at a depth less than `h₀`
  obtain ⟨r₀, hr₀, hdepth⟩ : ∃ r₀ > 0, ∀ u s t : ℝ, |u - e| < r₀ → |s - t₀| < r₀ →
      |t - t₀| < r₀ → |(familyCurve G κ u s).2.1 - (familyCurve G κ u t).2.1| < h₀ := by
    have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        (familyCurve G κ z.1 z.2.1).2.1 - (familyCurve G κ z.1 z.2.2).2.1 := by
      have h1 : Continuous fun z : ℝ × ℝ × ℝ => familyCurve G κ z.1 z.2.1 :=
        hγc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have h2 : Continuous fun z : ℝ × ℝ × ℝ => familyCurve G κ z.1 z.2.2 :=
        hγc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (continuous_fst.comp (continuous_snd.comp h1)).sub
        (continuous_fst.comp (continuous_snd.comp h2))
    have hev : ∀ᶠ z in 𝓝 ((e, t₀, t₀) : ℝ × ℝ × ℝ),
        |(familyCurve G κ z.1 z.2.1).2.1 - (familyCurve G κ z.1 z.2.2).2.1| < h₀ := by
      refine (continuous_abs.comp hc).continuousAt.eventually_lt continuousAt_const ?_
      simpa using hh₀
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r₀, hr₀, fun u s t hu hs ht => hball (y := (u, s, t)) ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu (max_lt hs ht)
  obtain ⟨ρ, hρ, hnear⟩ := h.exists_forall_mem_closedBall_imp hG hr₀
  refine ⟨k, ρ, hρ, fun x₀ x₁ hx₀ hx₀' hx₁ hx₁' => ⟨ρ, hρ, fun a' b' ha' ha'' hb' hb'' => ?_⟩⟩
  -- the parameters near that of the cusp lie over the open window
  obtain ⟨r₁, hr₁, hr₁₀, hwin⟩ : ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∀ u t : ℝ, |u - e| < r₁ → |t - t₀| < r₁ →
      x₀ < (familyCurve G κ u t).1 ∧ (familyCurve G κ u t).1 < x₁ ∧
        a' < (familyCurve G κ u t).2.2 ∧ (familyCurve G κ u t).2.2 < b' := by
    have hc : Continuous fun z : ℝ × ℝ => projCurve G κ z.1 z.2 :=
      (hG.contDiff_projCurve κ).continuous
    have hmem : projCurve G κ e t₀ ∈ Ioo x₀ x₁ ×ˢ Ioo a' b' := ⟨⟨hx₀', hx₁⟩, ⟨ha'', hb'⟩⟩
    have hev : ∀ᶠ z in 𝓝 ((e, t₀) : ℝ × ℝ), projCurve G κ z.1 z.2 ∈ Ioo x₀ x₁ ×ˢ Ioo a' b' :=
      hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min r r₀, lt_min hr hr₀, min_le_right _ _, fun u t hu ht => ?_⟩
    have h1 : projCurve G κ u t ∈ Ioo x₀ x₁ ×ˢ Ioo a' b' := by
      refine hball (y := (u, t)) ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hu.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))
    exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
  obtain ⟨δ₁, hδ₁, hlocB⟩ := Metric.eventually_nhds_iff.1 (hloc r₁ hr₁)
  obtain ⟨δ₂, hδ₂, hnearB⟩ := Metric.eventually_nhds_iff.1 hnear
  have hev : ∀ᶠ u in 𝓝[≠] e, dist u e < min (min δ₁ δ₂) r₁ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds e (lt_min (lt_min hδ₁ hδ₂) hr₁))
  filter_upwards [hev] with u hu hM
  have hu₁ : dist u e < δ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ : dist u e < δ₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hur : |u - e| < r₁ := by
    rw [← Real.dist_eq]
    exact hu.trans_le (min_le_right _ _)
  -- the pairs of small depth have parameters near that of the cusp
  have hpairs : ∀ u' : ℝ, dist u' e < δ₁ → ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ,
      ∀ ε ∈ Ioc (0 : ℝ) h₀,
      familyCurve G κ u' s = familyCurve G κ u' t + ε • ((0, -1, 0) : ℝ × ℝ × ℝ) →
      ∃ s' t' : ℝ, |s' - t₀| < r₁ ∧ |t' - t₀| < r₁ ∧
        familyCurve G κ u' s' = familyCurve G κ u' s ∧
        familyCurve G κ u' t' = familyCurve G κ u' t := by
    intro u' hu' s hs t ht ε hε hp
    obtain ⟨m, n, hmn, hsm, htn⟩ := hlocB hu' s hs t ht ε hε hp
    exact ⟨s - m, t - n, hsm, htn, EventBigon.familyCurve_sub_int G κ u' s fun hl => (hmn hl).1,
      EventBigon.familyCurve_sub_int G κ u' t fun hl => (hmn hl).2⟩
  -- no pair of depth `h₀` near the event time
  have hK1 : ∀ u' : ℝ, dist u' e < δ₁ → |u' - e| < r₁ → (G u').NoPairAt κ h₀ := by
    intro u' hu' hu'r
    rw [noPairAt_iff_familyCurve]
    intro s hs t ht hp
    obtain ⟨s', t', hs', ht', es, et⟩ := hpairs u' hu' s hs t ht h₀ ⟨hh₀, le_rfl⟩ hp
    have h1 := hdepth u' s' t' (hu'r.trans_le hr₁₀) (hs'.trans_le hr₁₀) (ht'.trans_le hr₁₀)
    rw [es, et, hp, hy] at h1
    have h2 : (familyCurve G κ u' t).2.1 - h₀ - (familyCurve G κ u' t).2.1 = -h₀ := by ring
    rw [h2, abs_neg, abs_of_pos hh₀] at h1
    exact lt_irrefl _ h1
  have hconst : (G u).depthLinking κ h₀ = (G e).depthLinking κ h₀ := by
    refine depthLinking_eq_of_forall_noPairAt hG hh₀ hh₀ fun τ hτ => ?_
    have e1 : h₀ + τ * (h₀ - h₀) = h₀ := by ring
    have e2 : u + τ * (e - u) - e = (1 - τ) * (u - e) := by ring
    have e3 : |u + τ * (e - u) - e| ≤ |u - e| := by
      rw [e2, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])
    rw [e1]
    refine hK1 _ ?_ (e3.trans_lt hur)
    rw [Real.dist_eq]
    exact e3.trans_lt (by rw [← Real.dist_eq]; exact hu₁)
  have himm : (G u).IsProjImmersed := hM.generic.1
  -- the points of a pair of small depth lie over the open window
  have hK3 : ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ, ∀ ε ∈ Ioc (0 : ℝ) h₀,
      familyCurve G κ u s = familyCurve G κ u t + ε • ((0, -1, 0) : ℝ × ℝ × ℝ) →
      x₀ < (familyCurve G κ u s).1 ∧ (familyCurve G κ u s).1 < x₁ ∧
        a' < (familyCurve G κ u s).2.2 ∧ (familyCurve G κ u s).2.2 < b' := by
    intro s hs t ht ε hε hp
    obtain ⟨s', t', hs', ht', es, et⟩ := hpairs u hu₁ s hs t ht ε hε hp
    rw [← es]
    exact hwin u s' hur hs'
  have hjet : ∀ s ∈ familyDomain κ,
      (familyCurve G κ u s, deriv (familyCurve G κ u) s) ∈ (G u).jets := fun s hs =>
    (mem_jets_iff_familyCurve G u).2 ⟨κ, s, hs, rfl⟩
  refine ⟨fun hA => ?_, fun q p s t hq1 hq2 hq3 hq4 hX hB => ?_⟩
  · -- no double point in the window
    have hno : ∀ ε ∈ Ioc (0 : ℝ) h₀, (G u).NoPairAt κ ε := by
      intro ε hε
      rw [noPairAt_iff_familyCurve]
      intro s hs t ht hp
      obtain ⟨w1, w2, w3, w4⟩ := hK3 s hs t ht ε hε hp
      have e1 : familyCurve G κ u s = familyCurve G κ u t :=
        hA _ (hjet s hs) _ (hjet t ht) (by rw [hp]; exact hpr _ _) w1 w2 ⟨w3.le, w4.le⟩
      have e2 := hy (familyCurve G κ u t) ε
      rw [← hp, e1] at e2
      linarith [hε.1]
    rw [boardNumber_eq_depthLinking himm hh₀ hno, hconst, hk]
    field_simp
  · -- one crossing in the window
    obtain ⟨j, hj, j', hj', hjq, hj'q, hlt, honly2, hdet, hsign⟩ := hX.exists_front_back
    obtain ⟨k₁, τ₁, hτ₁, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj
    obtain ⟨k₂, τ₂, hτ₂, rfl⟩ := (mem_jets_iff_familyCurve G u).1 hj'
    simp only at hjq hj'q hlt honly2 hdet hsign
    have hqball : q ∈ Metric.closedBall (projCurve G κ e t₀) ρ := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨hk₁, m₁, hm₁, hτ₁'⟩ := hnearB hu₂ k₁ τ₁ hτ₁ (by rw [hjq]; exact hqball)
    obtain ⟨hk₂, m₂, hm₂, hτ₂'⟩ := hnearB hu₂ k₂ τ₂ hτ₂ (by rw [hj'q]; exact hqball)
    obtain rfl : κ = k₁ := hk₁.symm
    obtain rfl : κ = k₂ := hk₂.symm
    obtain ⟨d, hd_def⟩ : ∃ d : ℝ,
        d = (familyCurve G κ u τ₂).2.1 - (familyCurve G κ u τ₁).2.1 := ⟨_, rfl⟩
    have hdpos : 0 < d := by
      rw [hd_def]
      exact sub_pos.2 hlt
    have e₁ := EventBigon.familyCurve_sub_int G κ u τ₁ hm₁
    have e₂ := EventBigon.familyCurve_sub_int G κ u τ₂ hm₂
    have hdlt : d < h₀ := by
      have h1 := hdepth u (τ₂ - m₂) (τ₁ - m₁) (hur.trans_le hr₁₀) hτ₂' hτ₁'
      rw [e₁, e₂, ← hd_def] at h1
      exact (le_abs_self _).trans_lt h1
    have hpair : familyCurve G κ u τ₁ =
        familyCurve G κ u τ₂ + d • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
      have hp : proj (familyCurve G κ u τ₁) = proj (familyCurve G κ u τ₂) :=
        hjq.trans hj'q.symm
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      simp only [proj] at h1 h2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa using h1
      · rw [hy, hd_def]
        ring
      · simpa using h2
    have huniq : ∀ ε ∈ Ioc (0 : ℝ) h₀, ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ,
        familyCurve G κ u s = familyCurve G κ u t + ε • ((0, -1, 0) : ℝ × ℝ × ℝ) →
        familyCurve G κ u s = familyCurve G κ u τ₁ ∧
          familyCurve G κ u t = familyCurve G κ u τ₂ := by
      intro ε hε s hs t ht hp
      obtain ⟨w1, w2, w3, w4⟩ := hK3 s hs t ht ε hε hp
      have hys : (familyCurve G κ u s).2.1 = (familyCurve G κ u t).2.1 - ε := by
        rw [hp, hy]
      have hne : familyCurve G κ u s ≠ familyCurve G κ u t := fun e0 => by
        rw [e0] at hys
        linarith [hε.1]
      have hprst : proj (familyCurve G κ u s) = proj (familyCurve G κ u t) := by
        rw [hp]
        exact hpr _ _
      have hsq : proj (familyCurve G κ u s) = q :=
        hB _ (hjet s hs) _ (hjet t ht) hprst w1 w2 ⟨w3.le, w4.le⟩ hne
      have htq : proj (familyCurve G κ u t) = q := hprst.symm.trans hsq
      have c1 : familyCurve G κ u s = familyCurve G κ u τ₁ ∨
          familyCurve G κ u s = familyCurve G κ u τ₂ := honly2 _ (hjet s hs) hsq
      have c2 : familyCurve G κ u t = familyCurve G κ u τ₁ ∨
          familyCurve G κ u t = familyCurve G κ u τ₂ := honly2 _ (hjet t ht) htq
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · exact absurd (c1.trans c2.symm) hne
      · exact ⟨c1, c2⟩
      · rw [c1, c2] at hys
        linarith [hε.1]
      · exact absurd (c1.trans c2.symm) hne
    have hno : ∀ ε ∈ Ioc (0 : ℝ) (d / 2), (G u).NoPairAt κ ε := by
      intro ε hε
      rw [noPairAt_iff_familyCurve]
      intro s hs t ht hp
      obtain ⟨c1, c2⟩ := huniq ε ⟨hε.1, by linarith [hε.2]⟩ s hs t ht hp
      have e3 := hy (familyCurve G κ u t) ε
      rw [← hp, c1, c2, hpair, hy] at e3
      linarith [hε.2]
    have hjump := depthLinking_sub_eq (G u) κ (d := d) (h₁ := d / 2) (h₂ := h₀) (s₀ := τ₁)
      (t₀ := τ₂) (by positivity) (by linarith) hdlt hτ₁ hτ₂
      (by rw [comp_eq_familyCurve]; exact hpair)
      (fun ε hε s hs t ht hp => by
        rw [comp_eq_familyCurve] at hp ⊢
        exact huniq ε ⟨by linarith [hε.1], hε.2⟩ s hs t ht hp)
      (by rw [comp_eq_familyCurve]; exact hdet)
    rw [comp_eq_familyCurve, hsign] at hjump
    rw [boardNumber_eq_depthLinking himm (by positivity) hno]
    have e4 : (G u).depthLinking κ (d / 2) =
        4 * Real.pi * (k + if (p = true ↔ s = t) then 1 else -1) := by
      rw [hconst, hk] at hjump
      linarith
    rw [e4]
    field_simp


end TangleB

import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The plane near a crossing

Near a crossing the sum of the two branches is a chart of the plane in which the shadow of the
link is the two axes. A smoothed corner runs through an open quadrant of this chart.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

/-- A smooth function below `min x 0` that equals it away from a short interval about `0`,
negative at `0`, with a smooth step over that interval. -/
theorem exists_cornerProfile {ε : ℝ} (hε : 0 < ε) :
    ∃ A ρ : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ ρ ∧ A 0 < 0 ∧
      (∀ x, A x ≤ 0 ∧ A x ≤ x ∧ (|x| ≤ ε → -ε ≤ A x ∧ x - ε ≤ A x)) ∧
      (∀ x, x ≤ -ε → A x = x ∧ ρ x = 0) ∧ ∀ x, ε ≤ x → A x = 0 ∧ ρ x = 1 := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ ε = 2 * d := ⟨ε / 2, half_pos hε, by ring⟩
  set β : ℝ → ℝ := fun x => Real.smoothTransition (2 * (d ^ 2 - x ^ 2) / d ^ 2)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hout : ∀ x, d ≤ |x| → β x = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    nlinarith [sq_abs x, abs_nonneg x]
  have h0 : ∀ x, x ^ 2 ≤ d ^ 2 / 2 → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by linarith))
  refine ⟨fun x => β x * -d + (1 - β x) * min x 0,
    fun x => Real.smoothTransition ((x + 2 * d) / (4 * d)), ?_,
    Real.smoothTransition.contDiff.comp (by fun_prop), ?_, fun x => ?_, fun x hx => ⟨?_, ?_⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine ((hβ.mul contDiff_const).add ((contDiff_const.sub hβ).mul contDiff_id) :
        ContDiff ℝ ∞ fun y => β y * -d + (1 - β y) * y).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hx] with y hy using by rw [min_eq_left hy.le]
    · refine (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => -d).contDiffAt.congr_of_eventuallyEq ?_
      have : ∀ᶠ y : ℝ in 𝓝 0, y ^ 2 < d ^ 2 / 2 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
          (by simpa using sq_pos_of_pos hd)
      filter_upwards [this] with y hy using by simp [h0 y hy.le]
    · refine (hβ.mul contDiff_const : ContDiff ℝ ∞ fun y => β y * -d).contDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy using by simp [min_eq_right hy.le]
  · simp [h0 0 (by simp; positivity), hd]
  · have h₀ := Real.smoothTransition.nonneg (2 * (d ^ 2 - x ^ 2) / d ^ 2)
    have h₁ := Real.smoothTransition.le_one (2 * (d ^ 2 - x ^ 2) / d ^ 2)
    rcases le_or_gt d |x| with hx | hx
    · simp only [hout x hx, zero_mul, sub_zero, one_mul, zero_add]
      refine ⟨min_le_right _ _, min_le_left _ _, fun h => ?_⟩
      obtain ⟨h₂, h₃⟩ := abs_le.1 h
      exact ⟨le_min h₂ (by linarith), le_min (by linarith) (by linarith)⟩
    · obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
      have hm : -d ≤ min x 0 := le_min hx₁.le (by linarith)
      have hle : β x * -d + (1 - β x) * min x 0 ≤ min x 0 := by nlinarith
      refine ⟨hle.trans (min_le_right _ _), hle.trans (min_le_left _ _), fun _ => ?_⟩
      have : -d ≤ β x * -d + (1 - β x) * min x 0 := by nlinarith
      exact ⟨by linarith, by linarith⟩
  · simp [hout x (le_abs.2 (Or.inr (by linarith))), min_eq_left (show x ≤ 0 by linarith)]
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · simp [hout x (le_abs.2 (Or.inl (by linarith))), min_eq_right (show 0 ≤ x by linarith)]
  · exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))

namespace Link

variable {L : Link}

/-- Transversality at parameters anywhere on the line. -/
lemma IsGeneric.planeCross_ne_zero (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hne : ¬SameParam p q) (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) :
    planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0 := by
  have hfr := L.sameParam_fract'
  have := hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun e => hne ((hfr p).symm.trans (e ▸ hfr q)))
    (by rw [← L.shadow_eq_of_sameParam (hfr p), ← L.shadow_eq_of_sameParam (hfr q), h])
  rwa [← L.deriv_shadow_eq_of_sameParam (hfr p), ← L.deriv_shadow_eq_of_sameParam (hfr q)]
    at this

/-- The chart at a crossing whose two branches pass through `p` and `q`: the sum of their
shadows. -/
def crossingChart (L : Link) (p q : Fin L.numComponents × ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  L.shadow p.1 (p.2 + u.1) + L.shadow q.1 (q.2 + u.2) - L.shadow q.1 q.2

/-- On the first axis the chart at a crossing follows the first branch. -/
lemma crossingChart_fst (L : Link) (p q : Fin L.numComponents × ℝ) (a : ℝ) :
    L.crossingChart p q (a, 0) = L.shadow p.1 (p.2 + a) := by
  simp [crossingChart]

/-- On the second axis the chart at a crossing follows the second branch. -/
lemma crossingChart_snd {p q : Fin L.numComponents × ℝ}
    (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) (a : ℝ) :
    L.crossingChart p q (0, a) = L.shadow q.1 (q.2 + a) := by
  simp [crossingChart, h]

/-- In a small square of the chart at a crossing the branches are transversal, and the shadow of
the link is the two axes. -/
theorem IsGeneric.eventually_crossingChart (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hne : ¬SameParam p q) (hmeet : L.shadow p.1 p.2 = L.shadow q.1 q.2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      InjOn (L.crossingChart p q) (Icc (-ε) ε ×ˢ Icc (-ε) ε) ∧
      (∀ u ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, planeCross (deriv (L.shadow p.1) (p.2 + u.1))
        (deriv (L.shadow q.1) (q.2 + u.2)) ≠ 0) ∧
      ∀ u ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, ∀ r : Fin L.numComponents × ℝ,
        L.shadow r.1 r.2 = L.crossingChart p q u →
          u.2 = 0 ∧ SameParam r (p.1, p.2 + u.1) ∨ u.1 = 0 ∧ SameParam r (q.1, q.2 + u.2) := by
  have hcd : ∀ i, ContDiff ℝ 1 (L.shadow i) := L.contDiff_shadow
  set a := deriv (L.shadow p.1) p.2 with ha
  set b := deriv (L.shadow q.1) q.2 with hb
  have hcross : planeCross a b ≠ 0 := hL.planeCross_ne_zero hne hmeet
  set f : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ a).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hf
  obtain ⟨C, hC0, hC⟩ := LinearMap.exists_antilipschitzWith f.toLinearMap
    (LinearMap.ker_eq_bot'.2 fun h hh => by
      simp [hf] at hh
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hh
      simp at e₁ e₂
      have k₁ : h.1 * planeCross a b = 0 := by
        simp only [planeCross]; linear_combination b.2 * e₁ - b.1 * e₂
      have k₂ : h.2 * planeCross a b = 0 := by
        simp only [planeCross]; linear_combination a.1 * e₂ - a.2 * e₁
      simp [hcross] at k₁ k₂
      exact Prod.ext k₁ k₂)
  have hF : HasStrictFDerivAt (L.crossingChart p q) f 0 := by
    have h₁ : HasStrictDerivAt (fun x => L.shadow p.1 (p.2 + x)) a 0 :=
      (((hcd p.1).contDiffAt.hasStrictDerivAt (by simp)).scomp_of_eq (0 : ℝ)
        ((hasStrictDerivAt_id (0 : ℝ)).const_add p.2) (add_zero _).symm).congr_deriv
          (one_smul ℝ a)
    have h₂ : HasStrictDerivAt (fun x => L.shadow q.1 (q.2 + x)) b 0 :=
      (((hcd q.1).contDiffAt.hasStrictDerivAt (by simp)).scomp_of_eq (0 : ℝ)
        ((hasStrictDerivAt_id (0 : ℝ)).const_add q.2) (add_zero _).symm).congr_deriv
          (one_smul ℝ b)
    exact ((h₁.hasStrictFDerivAt.comp (0 : ℝ × ℝ) (f := Prod.fst) hasStrictFDerivAt_fst).add
      (h₂.hasStrictFDerivAt.comp (0 : ℝ × ℝ) (f := Prod.snd) hasStrictFDerivAt_snd)).sub_const _
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 (0 : ℝ × ℝ), InjOn (L.crossingChart p q) U := by
    have hev := hF.isLittleO.def (show (0 : ℝ) < 1 / (2 * C) by positivity)
    rw [nhds_prod_eq, eventually_prod_self_iff'] at hev
    obtain ⟨U, hU, h⟩ := hev
    refine ⟨U, hU, fun x hx y hy he => ?_⟩
    have h₁ := h x hx y hy
    have h₂ := hC.le_mul_dist x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ContinuousLinearMap.coe_coe] at h₂
    simp only [he, sub_self, zero_sub, norm_neg] at h₁
    by_contra hxy
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hC' : (0 : ℝ) < C := hC0
    have h₃ := mul_le_mul_of_nonneg_left h₁ hC'.le
    rw [show (C : ℝ) * (1 / (2 * C) * ‖x - y‖) = ‖x - y‖ / 2 by field_simp] at h₃
    linarith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  -- points of the shadow near the crossing lie on one of the two branches
  have hnear : ∀ i, ∀ᶠ z in 𝓝 (L.shadow q.1 q.2), ∀ t ∈ Icc (0 : ℝ) 1, L.shadow i t = z →
      ∃ c, |c| < δ ∧ (SameParam (i, t) (p.1, p.2 + c) ∨ SameParam (i, t) (q.1, q.2 + c)) := by
    refine fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    rcases ne_or_eq (L.shadow i t₀) (L.shadow q.1 q.2) with h | h
    · have hc : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => L.shadow i y.2 - y.1)
          (L.shadow q.1 q.2, t₀) :=
        (((hcd i).continuous.comp continuous_snd).sub continuous_fst).continuousAt
      filter_upwards [hc.eventually_ne (sub_ne_zero.2 h)] with y hy h' using
        absurd (sub_eq_zero.2 h') hy
    · have hclose : ∀ᶠ y : (ℝ × ℝ) × ℝ in 𝓝 (L.shadow q.1 q.2, t₀), |y.2 - t₀| < δ :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hδ)
      filter_upwards [hclose] with y hy _
      refine ⟨y.2 - t₀, hy, ?_⟩
      rcases hL.sameParam_or (p := q) (q := (i, t₀)) (r := p) h.symm hmeet.symm with
        ⟨e, k, hk⟩ | e | ⟨e, k, hk⟩
      · exact Or.inr ⟨e.symm, -k, by simp only at hk ⊢; push_cast; linarith⟩
      · exact absurd (SameParam.symm e) hne
      · exact Or.inl ⟨e, k, by simp only at hk ⊢; linarith⟩
  have hsmall : ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ u in 𝓝 0, P u) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, P u := by
    intro P hP
    obtain ⟨d, hd, hdP⟩ := Metric.eventually_nhds_iff.1 hP
    filter_upwards [Ioo_mem_nhdsGT hd] with ε hε u hu
    refine hdP (lt_of_le_of_lt ?_ hε.2)
    simp only [Set.mem_prod, mem_Icc] at hu
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 hu.1) (abs_le.2 hu.2)
  have hδ0 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, u ∈ Metric.ball (0 : ℝ × ℝ) δ := Metric.ball_mem_nhds 0 hδ
  have hcont : Tendsto (L.crossingChart p q) (𝓝 0) (𝓝 (L.shadow q.1 q.2)) := by
    simpa [crossingChart, hmeet] using hF.hasFDerivAt.continuousAt.tendsto
  have hdet : ∀ᶠ u : ℝ × ℝ in 𝓝 0, planeCross (deriv (L.shadow p.1) (p.2 + u.1))
      (deriv (L.shadow q.1) (q.2 + u.2)) ≠ 0 := by
    have h₁ := (hcd p.1).continuous_deriv le_rfl
    have h₂ := (hcd q.1).continuous_deriv le_rfl
    refine ContinuousAt.eventually_ne ?_ (by simpa using hcross)
    unfold planeCross
    fun_prop
  filter_upwards [hsmall hδ0, hsmall hdet, hsmall (hcont.eventually (eventually_all.2 hnear))]
    with ε hεU hεd hεn
  refine ⟨hinj.mono fun u hu => hδU (hεU u hu), hεd, fun u hu r hr => ?_⟩
  obtain ⟨c, hc, h⟩ := hεn u hu r.1 (Int.fract r.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (by rw [← hr, ← L.shadow_eq_of_sameParam (L.sameParam_fract' r)])
  have hu' := hδU (hεU u hu)
  have hball : ∀ v : ℝ × ℝ, |v.1| < δ → |v.2| < δ → v ∈ U := fun v h₁ h₂ => hδU (by
    simp [Prod.norm_def, h₁, h₂])
  rcases h with h | h <;> have hr' := (L.sameParam_fract' r).symm.trans h <;>
    have hsh := L.shadow_eq_of_sameParam hr'
  · have := hinj (hball (c, 0) hc (by simpa using hδ)) hu'
      (by rw [crossingChart_fst, hsh, hr])
    subst this
    exact Or.inl ⟨rfl, hr'⟩
  · have := hinj (hball (0, c) (by simpa using hδ) hc) hu'
      (by rw [crossingChart_snd hmeet, hsh, hr])
    subst this
    exact Or.inr ⟨rfl, hr'⟩

end Link

end Canon

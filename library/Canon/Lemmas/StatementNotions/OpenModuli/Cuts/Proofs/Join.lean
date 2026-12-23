/-
Joining two strips along the same arc.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Joining strips

Two local diffeomorphisms of the plane into a surface that agree on a piece of the first axis are
joined, the one before the piece and the other, perhaps reflected, after it.

## Main results

* `StatementNotions.OpenModuli.exists_join`
-/

open Set Filter Topology Manifold Function
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A smooth map of the plane with injective derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_injective_fderiv {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (h : Injective (fderiv ℝ f p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun q hq => hq.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f p).toLinearMap)).1 h⟩

/-- The derivative of a map along the coordinate lines. -/
theorem fderiv_apply_one_zero {f : ℝ × ℝ → ℝ × ℝ} {u v : ℝ} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (u, v)) (h : HasDerivAt (fun u => f (u, v)) w u) :
    fderiv ℝ f (u, v) (1, 0) = w :=
  (hf.hasFDerivAt.comp_hasDerivAt u
    (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v))).unique h

theorem fderiv_apply_zero_one {f : ℝ × ℝ → ℝ × ℝ} {u v : ℝ} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (u, v)) (h : HasDerivAt (fun v => f (u, v)) w v) :
    fderiv ℝ f (u, v) (0, 1) = w :=
  (hf.hasFDerivAt.comp_hasDerivAt v
    (HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id v))).unique h

/-- Two vectors with nonzero determinant are the values of an injective linear map. -/
theorem injective_of_det_ne_zero {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1 ≠ 0) : Injective D := by
  refine (injective_iff_map_eq_zero D).2 fun x hx => ?_
  have e : D x = x.1 • D (1, 0) + x.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [e] at hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h) ((mul_eq_zero.1 ?_).resolve_right h)
  · linear_combination (D (0, 1)).2 * h1 - (D (0, 1)).1 * h2
  · linear_combination (D (1, 0)).1 * h2 - (D (1, 0)).2 * h1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {F₁ F₂ : ℝ × ℝ → S} {u₀ : ℝ}

/-- Being a local diffeomorphism is an open condition. -/
theorem eventually_isLocalDiffeomorphAt {F : ℝ × ℝ → S} {p : ℝ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F p) :
    ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F q := by
  obtain ⟨Φ, hp, hΦ⟩ := h
  exact mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩

/-- Two strips along the same arc are read in each other's coordinates. -/
theorem exists_change (h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F₁ (u₀, 0))
    (h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F₂ (u₀, 0))
    (hc : ∀ᶠ u in 𝓝 u₀, F₁ (u, 0) = F₂ (u, 0)) :
    ∃ (β : ℝ × ℝ → ℝ × ℝ) (σ : ℝ), σ * σ = 1 ∧
      (∀ᶠ p in 𝓝 (u₀, 0), F₁ (β p) = F₂ p ∧ ContDiffAt ℝ ∞ β p) ∧
      ∀ᶠ u in 𝓝 u₀, β (u, 0) = (u, 0) ∧ 0 < σ * (fderiv ℝ β (u, 0) (0, 1)).2 := by
  have he := hc.self_of_nhds
  have hβ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (h₁.localInverse ∘ F₂) (u₀, 0) :=
    IsLocalDiffeomorphAt.comp (hf := h₂) (hg := he ▸ h₁.localInverse_isLocalDiffeomorphAt)
  set β := h₁.localInverse ∘ F₂
  have e1 : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), F₁ (β p) = F₂ p :=
    h₂.contMDiffAt.continuousAt.eventually (he ▸ h₁.localInverse_eventuallyEq_right)
  have hline : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 u₀) (𝓝 (u₀, 0)) :=
    (Continuous.prodMk_left 0).tendsto u₀
  have e2 : ∀ᶠ u in 𝓝 u₀, β (u, 0) = (u, 0) := by
    filter_upwards [hline.eventually h₁.localInverse_eventuallyEq_left, hc] with u hu hu'
    exact (congrArg h₁.localInverse hu').symm.trans hu
  have e3 : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), ContDiffAt ℝ ∞ β p :=
    (eventually_isLocalDiffeomorphAt hβ).mono fun p hp => hp.contMDiffAt.contDiffAt
  have hs := e3.self_of_nhds
  have hb : ContinuousAt (fun u => (fderiv ℝ β (u, 0) (0, 1)).2) u₀ :=
    (((hs.continuousAt_fderiv (by simp)).comp (f := fun u : ℝ => (u, (0 : ℝ)))
      hline).clm_apply continuousAt_const).snd
  have hb0 : (fderiv ℝ β (u₀, 0) (0, 1)).2 ≠ 0 := fun h => by
    have h1 : fderiv ℝ β (u₀, 0) (1, 0) = (1, 0) :=
      fderiv_apply_one_zero (hs.differentiableAt (by simp)) <|
        (HasDerivAt.prodMk (hasDerivAt_id u₀) (hasDerivAt_const u₀ 0)).congr_of_eventuallyEq e2
    have hi : Injective (fderiv ℝ β (u₀, 0)) := by
      rw [← mfderiv_eq_fderiv]
      exact (hβ.mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 : fderiv ℝ β (u₀, 0) (0, 1) =
        fderiv ℝ β (u₀, 0) ((fderiv ℝ β (u₀, 0) (0, 1)).1 • (1, 0)) := by
      rw [map_smul, h1]
      exact Prod.ext (by simp) (by simpa using h)
    simpa using congrArg Prod.snd (hi h2)
  obtain ⟨σ, hσ, hσb⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * (fderiv ℝ β (u₀, 0) (0, 1)).2 := by
    rcases hb0.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  exact ⟨β, σ, hσ, e1.and e3, e2.and ((continuousAt_const.mul hb).eventually (lt_mem_nhds hσb))⟩

/-- A smooth monotone function of `u` that is `0` up to `a` and `1` from `b` on. -/
def step (a b u : ℝ) : ℝ := Real.smoothTransition ((u - a) / (b - a))

theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_of_le {a b u : ℝ} (hab : a < b) (h : u ≤ a) : step a b u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hab).le)

theorem step_of_ge {a b u : ℝ} (hab : a < b) (h : b ≤ u) : step a b u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

theorem step_nonneg (a b u : ℝ) : 0 ≤ step a b u := Real.smoothTransition.nonneg _

theorem step_le_one (a b u : ℝ) : step a b u ≤ 1 := Real.smoothTransition.le_one _

/-- **Strips along the same arc are joined**, the second perhaps reflected. -/
theorem exists_join {ε : ℝ} (hε : 0 < ε)
    (h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F₁ (u₀, 0))
    (h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F₂ (u₀, 0))
    (hc : ∀ᶠ u in 𝓝 u₀, F₁ (u, 0) = F₂ (u, 0)) :
    ∃ (F : ℝ × ℝ → S) (σ δ : ℝ), σ * σ = 1 ∧ 0 < δ ∧ δ < ε ∧ (∀ p : ℝ × ℝ, p.1 ≤ u₀ → F p = F₁ p) ∧
      (∀ p : ℝ × ℝ, u₀ + δ ≤ p.1 → F p = F₂ (p.1, σ * p.2)) ∧
      ∀ u ∈ Icc u₀ (u₀ + δ), F (u, 0) = F₂ (u, 0) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) J ∞ F (u, 0) := by
  obtain ⟨β, σ, hσ, hβ, hβ0⟩ := exists_change h₁ h₂ hc
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hβ.and ((eventually_isLocalDiffeomorphAt h₁).and (eventually_isLocalDiffeomorphAt h₂)))
  obtain ⟨r', hr', h'⟩ := Metric.eventually_nhds_iff_ball.1 (hβ0.and hc)
  set δ := min ε (min r r') / 2
  have hδ : 0 < δ := by positivity
  have hlt : δ < min ε (min r r') := half_lt_self (by positivity)
  have hδr : δ < r := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδr' : δ < r' := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσ1 : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have hball : ∀ p : ℝ × ℝ, p ∈ Metric.ball (u₀, 0) r ↔ |p.1 - u₀| < r ∧ |p.2| < r := fun p => by
    simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
  have hσr : ∀ p : ℝ × ℝ, p ∈ Metric.ball (u₀, 0) r → (p.1, σ * p.2) ∈ Metric.ball (u₀, 0) r :=
    fun p hp => by
      rw [hball] at hp ⊢
      exact ⟨hp.1, by rw [abs_mul, hσ1, one_mul]; exact hp.2⟩
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, σ * p.2) := by fun_prop
  set H : ℝ × ℝ → ℝ × ℝ := fun p =>
    p + step u₀ (u₀ + δ / 2) p.1 • (β (p.1, σ * p.2) - p)
  set F : ℝ × ℝ → S := fun p => if p.1 < u₀ + δ then F₁ (H p) else F₂ (p.1, σ * p.2)
  have hF1 : ∀ p : ℝ × ℝ, p.1 < u₀ + δ → F p = F₁ (H p) := fun p hp => if_pos hp
  have hF2 : ∀ p : ℝ × ℝ, u₀ + δ ≤ p.1 → F p = F₂ (p.1, σ * p.2) := fun p hp => if_neg hp.not_gt
  have hu₀ : u₀ < u₀ + δ / 2 := by linarith
  refine ⟨F, σ, δ, hσ, hδ, hlt.trans_le (min_le_left _ _), fun p hp => ?_, hF2, fun u hu => ?_⟩
  · rw [hF1 p (by linarith)]
    simp only [H, step_of_le hu₀ hp, zero_smul, add_zero]
  have hu' : |u - u₀| ≤ δ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hub : (u, (0 : ℝ)) ∈ Metric.ball (u₀, 0) r :=
    (hball _).2 ⟨hu'.trans_lt hδr, by simpa using hr⟩
  have hur' : u ∈ Metric.ball u₀ r' := by simpa [Real.dist_eq] using hu'.trans_lt hδr'
  obtain ⟨⟨hβu, hb⟩, hFu⟩ := h' u hur'
  have hnear := Metric.isOpen_ball.mem_nhds hub
  rcases hu.2.lt_or_eq with hlt | rfl
  · have hHu : H (u, 0) = (u, 0) := by simp [H, hβu]
    refine ⟨by rw [hF1 _ hlt, hHu, hFu], ?_⟩
    have hs : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), ContDiffAt ℝ ∞ H q := by
      filter_upwards [hnear] with q hq
      exact contDiffAt_id.add (((contDiff_step _ _).comp contDiff_fst).contDiffAt.smul
        (((h _ (hσr q hq)).1.2.comp q hR.contDiffAt).sub contDiffAt_id))
    have hH : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ H (u, 0) := by
      have hd := hs.self_of_nhds.differentiableAt (by simp)
      have h1 : HasDerivAt (fun u => H (u, 0)) (1, 0) u := by
        refine (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u 0)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hur'] with w hw
        simp [H, (h' w hw).1.1]
      have h2 : HasDerivAt (fun v => H (u, v)) ((0, 1) + step u₀ (u₀ + δ / 2) u •
          (σ • fderiv ℝ β (u, 0) (0, 1) - (0, 1))) 0 := by
        have h3 : HasDerivAt (fun v : ℝ => (u, v)) (0, 1) 0 :=
          HasDerivAt.prodMk (hasDerivAt_const 0 u) (hasDerivAt_id 0)
        have h4 : HasDerivAt (fun v : ℝ => (u, σ * v)) (σ • (0, 1)) 0 := by
          simpa using HasDerivAt.prodMk (hasDerivAt_const 0 u) ((hasDerivAt_id (0 : ℝ)).const_mul σ)
        have h5 : HasFDerivAt β (fderiv ℝ β (u, 0)) (u, σ * 0) := by
          simpa using ((h _ hub).1.2.differentiableAt (by simp)).hasFDerivAt
        have h6 := h5.comp_hasDerivAt 0 h4
        rw [map_smul] at h6
        exact h3.add ((h6.sub h3).const_smul (step u₀ (u₀ + δ / 2) u))
      refine isLocalDiffeomorphAt_of_injective_fderiv hs (injective_of_det_ne_zero (ne_of_gt ?_))
      rw [fderiv_apply_one_zero hd h1, fderiv_apply_zero_one hd h2]
      have h3 := step_nonneg u₀ (u₀ + δ / 2) u
      have h4 := step_le_one u₀ (u₀ + δ / 2) u
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]
        norm_num
      · nlinarith [mul_pos h5 hb]
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (hf := hH)
      (hg := hHu.symm ▸ (h _ hub).2.1)) ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with q hq
    exact (hF1 q hq).symm
  · refine ⟨by rw [hF2 _ le_rfl, mul_zero], ?_⟩
    have hσR : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, σ * p.2))
        (u₀ + δ, 0) := by
      refine isLocalDiffeomorphAt_of_injective_fderiv (.of_forall fun _ => hR.contDiffAt)
        (injective_of_det_ne_zero ?_)
      have hd := hR.differentiable (by simp) (u₀ + δ, 0)
      rw [fderiv_apply_one_zero hd (HasDerivAt.prodMk (hasDerivAt_id _)
          (hasDerivAt_const _ (σ * 0))),
        fderiv_apply_zero_one hd (HasDerivAt.prodMk (hasDerivAt_const _ _)
          ((hasDerivAt_id (0 : ℝ)).const_mul σ))]
      simpa using left_ne_zero_of_mul_eq_one hσ
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (hf := hσR)
      (g := F₂) (hg := by simpa using (h _ hub).2.2)) ?_
    filter_upwards [hnear, (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show u₀ + δ / 2 < u₀ + δ by linarith)] with q hq hq'
    rcases lt_or_ge q.1 (u₀ + δ) with h6 | h6
    · rw [hF1 q h6]
      simp only [H, step_of_ge hu₀ hq'.le, one_smul, add_sub_cancel]
      exact (h _ (hσr q hq)).1.1.symm
    · exact (hF2 q h6).symm

end StatementNotions.OpenModuli

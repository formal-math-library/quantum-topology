import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.LiftedField
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseWindow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Retimed

/-!
# The window of a Morse event frozen outside a disc

After a small change of time that depends on the place, the slices of a surface in normal form
rest outside a disc during a short window about the event, and they change within the disc only.

## Main results

* `LinkCobordism.HasMorseForm.exists_frozenWindow`.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.LinkCobordism.HasMorseForm

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t σ σ' r δ : ℝ} {h : ℝ × ℝ → ℝ}

/-- For a weight that is one near the origin and nought from the radius on, small windows have
isotopies after which the pictures at all times but the middle one are in general position and, in
the middle of the window, the time of the surface under a point is mixed by the weight from the
true time and the first one. -/
theorem exists_frozenWindow (hf : T.HasMorseForm t σ σ' r δ h) (hh : ContDiff ℝ ∞ h) (hr : 0 < r)
    (hδ : 0 < δ) (h0 : 0 ≤ t - δ) (h1 : t + δ ≤ 1) (hgen₀ : T.IsGenericOver t {(0 : ℝ × ℝ)}ᶜ)
    (hgen : ∀ τ, τ ≠ t → |τ - t| ≤ δ → T.IsGenericOver τ univ) :
    ∃ (w : ℝ → ℝ) (L : ℝ), Continuous w ∧ (∀ a, w a ∈ Icc (0 : ℝ) 1) ∧
      (∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) ∧ (∀ a, r ^ 2 / 2 ≤ a → w a = 0) ∧
      (∀ a b, |w a - w b| ≤ L * |a - b|) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ F, IsWindowIsotopy (t - 3 * ε) (t + 3 * ε) F ∧
        ∀ T' : LinkCobordism L₀ L₁, T'.carrier = F 1 '' T.carrier →
          (∀ τ, τ ≠ t → |τ - t| ≤ 3 * ε → T'.IsGenericOver τ univ) ∧
          (∀ q, q.2 = t → r ^ 2 / 16 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 → ¬ T'.IsCriticalPoint q) ∧
          ∀ (y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ), |τ - t| ≤ ε → ((y, τ) ∈ T'.carrier ↔
            (y, w (y 0 ^ 2 + y 1 ^ 2) * τ + (1 - w (y 0 ^ 2 + y 1 ^ 2)) * (t - ε)) ∈
              T.carrier) := by
  let β : ContDiffBump (0 : ℝ) := ⟨r ^ 2 / 4, r ^ 2 / 2, by positivity, by nlinarith⟩
  obtain ⟨Lw, hLw⟩ := (β.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport β.hasCompactSupport
    one_ne_zero
  have hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → β a = 1 := fun a ha ha' =>
    β.one_of_mem_closedBall (by simpa [Real.dist_eq, abs_of_nonneg ha] using ha')
  have hw0 : ∀ a, r ^ 2 / 2 ≤ a → β a = 0 := fun a ha =>
    β.zero_of_le_dist (by
      simpa [Real.dist_eq, abs_of_nonneg ((by positivity : 0 ≤ r ^ 2 / 2).trans ha)] using ha)
  refine ⟨β, Lw, β.continuous, fun a => ⟨β.nonneg, β.le_one⟩, hw1, hw0,
    fun a b => by simpa [Real.dist_eq] using hLw.dist_le_mul a b, ?_⟩
  -- space, the field and the bounds
  obtain ⟨M, hM, hTM⟩ := (T.isCompact.image continuous_fst).isBounded.subset_ball_lt 0
    (0 : R3)
  let B : ContDiffBump (0 : R3) := ⟨M, M + 1, hM, by linarith⟩
  let G : R3 → ℝ := fun x => (1 - β (x 0 ^ 2 + x 1 ^ 2)) * B x
  let W : ℝ × ℝ → ℝ := fun v => β (v.1 ^ 2 + v.2 ^ 2)
  have hG : ContDiff ℝ ∞ G := (contDiff_const.sub (β.contDiff.comp (by fun_prop))).mul B.contDiff
  have hGc : HasCompactSupport G := B.hasCompactSupport.mul_left
  have hW : ContDiff ℝ ∞ W := β.contDiff.comp (by fun_prop)
  have hWc : HasCompactSupport W := HasCompactSupport.intro
    (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) r) fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, not_and_or,
        not_le, not_le, Real.norm_eq_abs, Real.norm_eq_abs] at hv
      refine hw0 _ ?_
      rcases hv with hv | hv <;> nlinarith [abs_nonneg v.1, abs_nonneg v.2, sq_abs v.1, sq_abs v.2]
  obtain ⟨CG, hCG⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  obtain ⟨CW, hCW⟩ := (hWc.fderiv ℝ).exists_bound_of_continuous (hW.continuous_fderiv (by simp))
  set K : Set SpaceTime :=
    (Metric.closedBall (0 : R3) (M + 1) ×ˢ Icc (t - δ / 2) (t + δ / 2)) ∩
      {z | r ^ 2 / 4 ≤ z.1 0 ^ 2 + z.1 1 ^ 2}
  have hK : IsCompact K := ((ProperSpace.isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  obtain ⟨V, hV, hVc, htan, hend, hunit⟩ := T.exists_liftedField hK
    (fun q hq => ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩) fun q hq hc => by
      by_cases hqt : q.2 = t
      · refine (hgen₀.1 q ⟨hc.1, hqt, fun h0 => ?_⟩).1 hc
        obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h0)
        have := hq.2
        simp only [shadowPoint, Prod.fst_zero, Prod.snd_zero] at e₀ e₁
        simp [e₀, e₁] at this
        exact absurd this (not_le.2 (by positivity))
      · exact ((hgen q.2 hqt (abs_le.2 ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩)).1 q
          ⟨hc.1, rfl, trivial⟩).1 hc
  obtain ⟨N, hN⟩ := hVc.exists_bound_of_continuous hV.continuous
  set U : Set (ℝ × ℝ) := {v | r ^ 2 / 16 ≤ v.1 ^ 2 + v.2 ^ 2}
  have hU : IsClosed U := isClosed_le continuous_const (by fun_prop)
  obtain ⟨η, hη, hstab⟩ := T.exists_isGenericOver_of_small hU (hgen₀.mono fun v hv h0 => by
    replace hv : r ^ 2 / 16 ≤ v.1 ^ 2 + v.2 ^ 2 := hv
    rw [mem_singleton_iff.1 h0] at hv
    simp only [Prod.fst_zero, Prod.snd_zero] at hv
    nlinarith)
  set ε₀ := min (η / 6) (min (δ / 12)
    (min (η / (3 * (|CW| + 1))) (1 / (3 * (|CG| + 1) * (|N| + 1) + 1))))
  refine ⟨ε₀, by positivity, fun ε hε hle => ?_⟩
  have hb₁ : 6 * ε ≤ η := by linarith [hle.trans (min_le_left _ _)]
  have hb₂ : 12 * ε ≤ δ := by linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hb₃ : 3 * ε * |CW| ≤ η := by
    have h := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg CW]
  have hb₄ : 3 * ε * |CG| * |N| < 1 := by
    have h := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg CG, abs_nonneg N, mul_nonneg hε.le (abs_nonneg CG),
      mul_nonneg hε.le (abs_nonneg N)]
  let χ : ContDiffBump t := ⟨ε, 2 * ε, hε, by linarith⟩
  let c : ℝ → ℝ := fun τ => χ τ * (t - ε - τ)
  have hc : ContDiff ℝ ∞ c := χ.contDiff.mul (contDiff_const.sub contDiff_id)
  have hc0 : ∀ τ, 2 * ε ≤ |τ - t| → c τ = 0 := fun τ hτ => by
    have h0 : χ τ = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hτ)
    simp [c, h0]
  have hc3 : ∀ τ, |c τ| ≤ 3 * ε := fun τ => by
    by_cases hτ : 2 * ε ≤ |τ - t|
    · rw [hc0 τ hτ, abs_zero]
      positivity
    · push Not at hτ
      rw [abs_lt] at hτ
      simp only [c, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
        (abs_le.2 ⟨by linarith, by linarith⟩)
  let θ : SpaceTime → ℝ := fun z => G z.1 * c z.2
  let Θ : (ℝ × ℝ) × ℝ → ℝ := fun q => (1 - W q.1) * c q.2
  have hθ : ContDiff ℝ ∞ θ := (hG.comp contDiff_fst).mul (hc.comp contDiff_snd)
  have hθc : HasCompactSupport θ := HasCompactSupport.intro
    ((hGc.isCompact).prod (isCompact_closedBall t (2 * ε))) fun z hz => by
      simp only [mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · simp [θ, image_eq_zero_of_notMem_tsupport hz]
      · rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hz
        simp [θ, hc0 _ hz.le]
  have hθ3 : ∀ z, |θ z| ≤ 3 * ε := fun z => by
    have h01 : |G z.1| ≤ 1 := by
      simp only [G, abs_mul]
      refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (abs_le.2 ⟨?_, B.le_one⟩)
      all_goals linarith [β.nonneg (x := z.1 0 ^ 2 + z.1 1 ^ 2),
        β.le_one (x := z.1 0 ^ 2 + z.1 1 ^ 2), B.nonneg (x := z.1)]
    simp only [θ, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h01).trans (hc3 _)
  have hθunit : ∀ z, θ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (V (z.1, z.2 + s * θ z)).2 = 1 :=
      fun z hz s hs => by
    refine hunit _ ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hB : B z.1 = 0 := B.zero_of_le_dist (by simpa using hlt.le)
      exact hz (by simp [θ, G, hB])
    · have h2 : |z.2 - t| < 2 * ε := lt_of_not_ge fun h => hz (by simp [θ, hc0 _ h])
      have h3 : |s * θ z| ≤ 3 * ε := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hθ3 z)
      rw [abs_lt] at h2
      rw [abs_le] at h3
      exact ⟨by linarith, by linarith⟩
    · show r ^ 2 / 4 ≤ z.1 0 ^ 2 + z.1 1 ^ 2
      by_contra hlt
      push Not at hlt
      exact hz (by simp [θ, G, hw1 _ (by positivity) hlt.le])
  have hθsmall : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      s * fderiv ℝ θ z ((V (z.1, z.2 + s * θ z)).1, 0) < 1 := fun z s hs => by
    have hd := ((hG.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ R3 ℝ).hasFDerivAt).mul
      ((hc.differentiable (by simp) z.2).hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt)
    set v := (V (z.1, z.2 + s * θ z)).1
    have hv : ‖v‖ ≤ |N| := (le_max_left _ _).trans ((hN _).trans (le_abs_self N))
    have he : fderiv ℝ θ z (v, 0) = c z.2 * fderiv ℝ G z.1 v := by
      have hd' : HasFDerivAt θ _ z := hd
      rw [hd'.fderiv]
      simp
    have hb : |fderiv ℝ G z.1 v| ≤ |CG| * |N| :=
      ((fderiv ℝ G z.1).le_opNorm v).trans
        (mul_le_mul ((hCG _).trans (le_abs_self CG)) hv (norm_nonneg _) (abs_nonneg _))
    refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hb₄
    rw [abs_mul, he, abs_mul, abs_of_nonneg hs.1, mul_assoc (3 * ε)]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans
      (mul_le_mul (hc3 _) hb (abs_nonneg _) (by positivity))
  obtain ⟨F, hF, hF', hF0, hF2, hFfix, hFimg⟩ :=
    T.exists_retimed hV hVc htan hend hθ hθc hθunit hθsmall
  refine ⟨F, ⟨hF, hF', hF0, hF2, fun s z hz => hFfix s z ?_⟩, fun T' hT' => ?_⟩
  · have : c z.2 = 0 := hc0 _ (by
      rw [mem_Ioo, not_and, not_lt] at hz
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      linarith [hz (by linarith)])
    simp [θ, this]
  -- the changed surface
  have hcar : T'.carrier = {z : SpaceTime | (z.1, z.2 + Θ (shadowPoint z, z.2)) ∈ T.carrier} := by
    rw [hT', hFimg]
    ext z
    by_cases hz : z.1 ∈ Prod.fst '' T.carrier
    · have hB : B z.1 = 1 := B.one_of_mem_closedBall (Metric.ball_subset_closedBall (hTM hz))
      simp [θ, Θ, G, W, hB, shadowPoint]
    · exact iff_of_false (fun h => hz ⟨_, h, rfl⟩) fun h => hz ⟨_, h, rfl⟩
  have hΘ : Differentiable ℝ Θ :=
    (((contDiff_const.sub (hW.comp contDiff_fst)).mul (hc.comp contDiff_snd))).differentiable
      (by simp)
  have hin : T'.HasMorseForm t σ σ' (r / 2) δ h := fun y τ hτ hy => by
    have hw : β (y 0 ^ 2 + y 1 ^ 2) = 1 := hw1 _ (by positivity) (by linarith)
    rw [← hf y τ hτ (by nlinarith), hcar]
    simp [Θ, W, shadowPoint, hw]
  have hout : ∀ τ, |τ - t| ≤ 3 * ε → T'.IsGenericOver τ U := fun τ hτ =>
    hstab T' Θ hΘ hcar τ fun x _ => by
    have hΘ3 : |Θ (x, τ)| ≤ 3 * ε := by
      simp only [Θ, W, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (hc3 τ)
      all_goals linarith [β.nonneg (x := x.1 ^ 2 + x.2 ^ 2), β.le_one (x := x.1 ^ 2 + x.2 ^ 2)]
    refine ⟨abs_le.2 ?_, fun v => ?_⟩
    · rw [abs_le] at hΘ3 hτ
      exact ⟨by linarith, by linarith⟩
    · have hd := (((hW.differentiable (by simp) x).hasFDerivAt.comp (x, τ)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt).const_sub 1).mul
        ((hc.differentiable (by simp) τ).hasFDerivAt.comp (x, τ)
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt)
      have he : fderiv ℝ Θ (x, τ) (v, 0) = -(c τ * fderiv ℝ W x v) := by
        have hd' : HasFDerivAt Θ _ (x, τ) := hd
        rw [hd'.fderiv]
        simp
      rw [he, abs_neg, abs_mul]
      calc |c τ| * |fderiv ℝ W x v| ≤ 3 * ε * (|CW| * ‖v‖) :=
            mul_le_mul (hc3 τ) (((fderiv ℝ W x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((hCW x).trans (le_abs_self CW)) (norm_nonneg v)))
              (abs_nonneg _) (by positivity)
        _ ≤ η * ‖v‖ := by nlinarith [norm_nonneg v]
  refine ⟨fun τ hne hτ => ?_, fun q hqt hqr hq =>
    ((hout t (by simp [hε.le])).1 q ⟨hq.1, hqt, hqr⟩).1 hq, fun y τ hτ => ?_⟩
  · refine ((hout τ hτ).union (hin.isGenericOver hh (by linarith) hne)).mono fun v _ => ?_
    rcases le_or_gt (r ^ 2 / 16) (v.1 ^ 2 + v.2 ^ 2) with e | e
    · exact Or.inl e
    · exact Or.inr (show _ < (r / 2) ^ 2 by nlinarith)
  · have hχ : χ τ = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hτ)
    rw [hcar, mem_ofPred_eq]
    have : τ + Θ (shadowPoint (y, τ), τ) =
        β (y 0 ^ 2 + y 1 ^ 2) * τ + (1 - β (y 0 ^ 2 + y 1 ^ 2)) * (t - ε) := by
      simp [Θ, W, c, hχ, shadowPoint]
      ring
    simp only [this]

end Canon.LinkCobordism.HasMorseForm

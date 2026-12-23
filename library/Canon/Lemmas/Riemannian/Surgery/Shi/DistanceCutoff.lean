/-
Cutoffs with barriers from a distance with barriers.
-/
import Canon.Lemmas.Riemannian.Surgery.Shi.Step
import Canon.Lemmas.Riemannian.TubeWarp

/-!
# Cutoffs from a distance

A function `ρ` of time and point with the behaviour of the distance from a fixed point along a
Ricci flow - upper barriers `φ` with `|dφ|² ≤ L` and `(Δ - ∂) φ ≤ L` where `r₁ < ρ < r₂` - gives a
cutoff in the sense of `Riemannian.Shi.IsBarrierCutoff` that is `1` for `ρ ≤ (r₁ + r₂) / 2` and
`0` for `r₂ ≤ ρ`.

* `Riemannian.Shi.distanceProfile`: the profile, the square of a smooth step.
* `Riemannian.Shi.exists_isBarrierCutoff_comp`: the cutoff, with a constant that depends on
  `r₁`, `r₂` and `L` alone.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

namespace Shi

/-- The square of a smooth step from `1` on `(-∞, (r₁ + r₂) / 2]` down to `0` on `[r₂, ∞)`. -/
noncomputable def distanceProfile (r₁ r₂ s : ℝ) : ℝ :=
  Real.smoothTransition (2 / (r₂ - r₁) * (r₂ - s)) ^ 2

/-- The profile is `1` up to the middle of `[r₁, r₂]`. -/
theorem distanceProfile_eq_one {r₁ r₂ s : ℝ} (hr : r₁ < r₂) (hs : s ≤ (r₁ + r₂) / 2) :
    distanceProfile r₁ r₂ s = 1 := by
  rw [distanceProfile, Real.smoothTransition.one_of_one_le, one_pow]
  rw [div_mul_eq_mul_div, one_le_div (sub_pos.2 hr)]
  linarith

/-- The profile vanishes from `r₂` on. -/
theorem distanceProfile_eq_zero {r₁ r₂ s : ℝ} (hr : r₁ < r₂) (hs : r₂ ≤ s) :
    distanceProfile r₁ r₂ s = 0 := by
  rw [distanceProfile, Real.smoothTransition.zero_of_nonpos, sq, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg two_pos.le (sub_nonneg.2 hr.le)) (by linarith)

/-- The profile is positive only below `r₂`. -/
theorem lt_of_distanceProfile_pos {r₁ r₂ s : ℝ} (hr : r₁ < r₂)
    (hs : 0 < distanceProfile r₁ r₂ s) : s < r₂ := by
  by_contra h
  exact hs.ne' (distanceProfile_eq_zero hr (not_lt.1 h))

/-- The profile decreases. -/
theorem antitone_distanceProfile {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    Antitone (distanceProfile r₁ r₂) := fun s t hst =>
  pow_le_pow_left₀ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg two_pos.le (sub_nonneg.2 hr.le)))) 2

/-- The profile is smooth. -/
theorem contDiff_distanceProfile (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (distanceProfile r₁ r₂) :=
  (contDiff_smoothTransition.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).pow 2

/-- **The derivatives of the profile.** The first is nonpositive, bounded and has square at most a
multiple of the profile; the second is bounded. -/
theorem exists_deriv_distanceProfile_bound {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ C, 0 ≤ C ∧ ∀ s, ∃ d₁ d₂, HasDerivAt (distanceProfile r₁ r₂) d₁ s ∧
      HasDerivAt (deriv (distanceProfile r₁ r₂)) d₂ s ∧ d₁ ≤ 0 ∧ -d₁ ≤ C ∧
      d₁ ^ 2 ≤ C * distanceProfile r₁ r₂ s ∧ |d₂| ≤ C := by
  obtain ⟨M, hM, hb⟩ := exists_abs_deriv_smoothTransition_le
  set k : ℝ := 2 / (r₂ - r₁) with hk
  have hk0 : 0 ≤ k := div_nonneg two_pos.le (sub_nonneg.2 hr.le)
  refine ⟨max (2 * k * M) (max (4 * k ^ 2 * M ^ 2) (2 * k ^ 2 * (M ^ 2 + M))),
    le_max_of_le_left (by positivity), fun s => ?_⟩
  set σ := Real.smoothTransition with hσ
  have hlin : ∀ s, HasDerivAt (fun s => k * (r₂ - s)) (-k) s := fun s => by
    simpa using ((hasDerivAt_id s).const_sub r₂).const_mul k
  have h1 : ∀ s, HasDerivAt (distanceProfile r₁ r₂)
      (-(2 * k) * (σ (k * (r₂ - s)) * deriv σ (k * (r₂ - s)))) s := fun s => by
    refine (((hasDerivAt_smoothTransition _).comp s (hlin s)).pow 2).congr_deriv ?_
    simp only [hσ, Function.comp_apply]
    push_cast
    ring
  have h2 : HasDerivAt (deriv (distanceProfile r₁ r₂))
      (2 * k ^ 2 * (deriv σ (k * (r₂ - s)) ^ 2 +
        σ (k * (r₂ - s)) * deriv (deriv σ) (k * (r₂ - s)))) s := by
    rw [show deriv (distanceProfile r₁ r₂) = fun s =>
      -(2 * k) * (σ (k * (r₂ - s)) * deriv σ (k * (r₂ - s))) from funext fun s => (h1 s).deriv]
    refine (((((hasDerivAt_smoothTransition _).comp s (hlin s)).mul
      ((hasDerivAt_deriv_smoothTransition _).comp s (hlin s))).const_mul (-(2 * k)))).congr_deriv ?_
    simp only [hσ, Function.comp_apply]
    ring
  obtain ⟨hd1, hd2⟩ := hb (k * (r₂ - s))
  have hσ0 : 0 ≤ σ (k * (r₂ - s)) := Real.smoothTransition.nonneg _
  have hσ1 : σ (k * (r₂ - s)) ≤ 1 := Real.smoothTransition.le_one _
  have hd0 : 0 ≤ deriv σ (k * (r₂ - s)) := Real.smoothTransition.monotone.deriv_nonneg
  rw [abs_of_nonneg hd0] at hd1
  refine ⟨_, _, h1 s, h2, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg hk0 hσ0) hd0]
  · refine le_trans ?_ (le_max_left _ _)
    have := mul_le_mul hσ1 hd1 hd0 zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * k by positivity)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (sq_nonneg _))
    rw [show distanceProfile r₁ r₂ s = σ (k * (r₂ - s)) ^ 2 from rfl]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd1 2)
      (show (0 : ℝ) ≤ 4 * k ^ 2 * σ (k * (r₂ - s)) ^ 2 by positivity)]
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * k ^ 2 by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [abs_pow, abs_of_nonneg hd0]
      exact pow_le_pow_left₀ hd0 hd1 2
    · rw [abs_mul, abs_of_nonneg hσ0]
      exact (mul_le_mul hσ1 hd2 (abs_nonneg _) zero_le_one).trans (one_mul M).le



/-- **A cutoff from a distance.** The profile of a continuous function with compact sublevel,
with upper barriers as the distance has, is a cutoff with barriers. -/
theorem exists_isBarrierCutoff_comp (n : ℕ) {r₁ r₂ L : ℝ} (hr : r₁ < r₂) (hL : 0 ≤ L) :
    ∃ A, 0 ≤ A ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a b : ℝ) (ρ : ℝ → M → ℝ),
      ContinuousOn (Function.uncurry ρ) (Icc a b ×ˢ univ) →
      (∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc a b, ∀ x, ρ t x < r₂ → x ∈ K) →
      (∀ t ∈ Ioc a b, ∀ x, r₁ < ρ t x → ρ t x < r₂ →
        ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ' : ℝ),
          IsOpen V ∧ Global.chartPt x ∈ V ∧ ContDiffOn ℝ ∞ (φ t) V ∧
          φ t (Global.chartPt x) = ρ t x ∧
          (∀ᶠ z in 𝓝 (Global.chartPt x),
            ρ t ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z) ≤ φ t z) ∧
          (∀ᶠ r in 𝓝[Icc a t] t, ρ r x ≤ φ r (Global.chartPt x)) ∧
          HasDerivWithinAt (fun r => φ r (Global.chartPt x)) φ' (Icc a t) t ∧
          Coord.gradInner (Global.chartG (g t) x) (φ t) (φ t) (Global.chartPt x) ≤ L ∧
          Coord.lap (Global.chartG (g t) x) (φ t) (Global.chartPt x) - φ' ≤ L) →
      IsBarrierCutoff g a b A (fun t x => distanceProfile r₁ r₂ (ρ t x)) := by
  obtain ⟨C, hC, hψ⟩ := exists_deriv_distanceProfile_bound hr
  refine ⟨2 * C * L, by positivity, fun {M} _ _ _ g a b ρ hcont hK hbar => ?_⟩
  set ψ := distanceProfile r₁ r₂ with hψdef
  have hψc : ContDiff ℝ ∞ ψ := contDiff_distanceProfile r₁ r₂
  refine ⟨hψc.continuous.comp_continuousOn hcont, fun t _ x => sq_nonneg _,
    fun t _ x => pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _),
    ?_, fun t ht x hx => ?_⟩
  · obtain ⟨K, hKc, hKsub⟩ := hK
    exact ⟨K, hKc, fun t ht x hxK => distanceProfile_eq_zero hr
      (not_lt.1 fun h => hxK (hKsub t ht x h))⟩
  have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he
  set y := Global.chartPt (n := n) x with hy
  have hyT : y ∈ e.target := Global.chartPt_mem x
  have hzy : e.symm y = x := e.left_inv (mem_chart_source _ x)
  rcases le_or_gt (ρ t x) r₁ with hlow | hhigh
  · -- the cutoff is constant near the point
    have hlt : ρ t x < (r₁ + r₂) / 2 := by linarith
    have hsp : ContinuousAt (fun z => ρ t (e.symm z)) y := by
      have h : ContinuousOn (fun z => ρ t (e.symm z)) e.target :=
        hcont.comp (continuousOn_const.prodMk e.continuousOn_symm) fun z _ => ⟨htI, mem_univ _⟩
      exact h.continuousAt (e.open_target.mem_nhds hyT)
    have htm : ContinuousWithinAt (fun r => ρ r x) (Icc a t) t := by
      have h : ContinuousOn (fun r => ρ r x) (Icc a t) :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨⟨hr.1, hr.2.trans ht.2⟩, mem_univ _⟩
      exact h t ⟨htI.1, le_rfl⟩
    refine ⟨e.target, fun _ _ => 1, 0, e.open_target, hyT, contDiffOn_const,
      (distanceProfile_eq_one hr hlt.le).symm, ?_, ?_, hasDerivWithinAt_const _ _ _, ?_, ?_⟩
    · filter_upwards [hsp.eventually_mem (Iio_mem_nhds (by rwa [hzy]))] with z hz
      exact (distanceProfile_eq_one hr (le_of_lt hz)).ge
    · filter_upwards [htm.eventually_mem (Iio_mem_nhds hlt)] with r hr'
      exact (distanceProfile_eq_one hr (le_of_lt hr')).ge
    · rw [Coord.gradInner_const_right]
      exact mul_nonneg (by positivity) (sq_nonneg _)
    · rw [Coord.lap_const]
      linarith [show 0 ≤ 2 * C * L by positivity]
  obtain ⟨V, φ, φ', hVo, hyV, hφs, hφy, hφsp, hφt, hφ', hgrad, hheat⟩ :=
    hbar t ht x hhigh (lt_of_distanceProfile_pos hr hx)
  obtain ⟨d₁, d₂, hd₁, hd₂, hd0, hdC, hdsq, hd2C⟩ := hψ (ρ t x)
  set U := e.target ∩ V with hU
  have hmG := Global.isMetricOn_chartG (g t) x
  have hUo : IsOpen U := e.open_target.inter hVo
  have hφU : ContDiffOn ℝ ∞ (φ t) U := hφs.mono inter_subset_right
  have hφd := Coord.differentiableAt_of_contDiffOn hUo hφU ⟨hyT, hyV⟩
  have hd₁' : HasDerivAt ψ d₁ (φ t y) := hφy.symm ▸ hd₁
  have hq : 0 ≤ Coord.gradInner (Global.chartG (g t) x) (φ t) (φ t) y :=
    Coord.gradInner_self_nonneg hmG hyT (φ t)
  refine ⟨V, fun r => ψ ∘ φ r, d₁ * φ', hVo, hyV, hψc.comp_contDiffOn hφs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg ψ hφy
  · filter_upwards [hφsp] with z hz
    exact antitone_distanceProfile hr hz
  · filter_upwards [hφt] with r hr'
    exact antitone_distanceProfile hr hr'
  · exact hd₁'.comp_hasDerivWithinAt t hφ'
  · change Coord.gradInner _ (ψ ∘ φ t) (ψ ∘ φ t) y ≤ 2 * C * L * ψ (ρ t x)
    rw [Coord.gradInner_comp_left hφd hd₁', Coord.gradInner_comp_right hφd hd₁', ← mul_assoc,
      ← sq]
    have h1 := mul_le_mul hdsq hgrad hq (mul_nonneg hC (sq_nonneg _))
    have h2 : 0 ≤ C * ψ (ρ t x) * L := mul_nonneg (mul_nonneg hC (sq_nonneg _)) hL
    linarith
  · change d₁ * φ' - Coord.lap _ (ψ ∘ φ t) y ≤ 2 * C * L
    rw [Coord.lap_comp (φ' := deriv ψ) hUo hφU ⟨hyT, hyV⟩
      (Eventually.of_forall fun s => ((hψc.differentiable (by simp)) s).hasDerivAt)
      (hφy.symm ▸ hd₂), hd₁'.deriv]
    have h1 := mul_le_mul_of_nonneg_left hheat (neg_nonneg.2 hd0)
    have h2 := mul_le_mul_of_nonneg_right hdC hL
    have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hd2C) hq
    have h4 := mul_le_mul_of_nonneg_left hgrad hC
    nlinarith

end Shi

end Riemannian

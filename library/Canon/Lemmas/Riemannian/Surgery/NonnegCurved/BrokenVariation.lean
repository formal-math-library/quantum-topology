/-
Upper supports of the distance along a geodesic under a lower bound of sectional curvature.
-/
import Canon.Lemmas.Riemannian.Geodesic.Coordinate
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Interpolation
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Broken second variation

Let `c` be a geodesic on `[0,1]` in an open set with sectional curvature at least `-k ≤ 0` and let
a curve through `c 1` have velocity `w` and covariant acceleration zero there.  Its point at time
`s` has distance at most `√(L² + 2 s ⟨w, c'⟩ + s² ((1 + k L²) |w|² + ε))` from `c 0`, for small `s`
(`Riemannian.eventually_riemannianEDist_le_of_sectional_ge`; `_nonneg` is the case `k = 0`, and
`_ge_normal` keeps that only the normal part of `w` sees the curvature).  The geodesic is cut in
pieces inside charts; the curves at the cuts are taken with covariant acceleration zero, so that no
boundary terms remain.
-/

open Set Filter MeasureTheory Bundle
open scoped Topology ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {τ : E → E}

/-- A curve of vanishing covariant acceleration at time `0` has vanishing covariant acceleration
in other coordinates. -/
theorem exists_secondOrder_comp (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') {W : Set E}
    (hW : IsOpen W) (hτ : ContDiffOn ℝ ∞ τ W) {δ : ℝ} (hδ : 0 < δ) {α α₁ α₂ : ℝ → E}
    (dα : ∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s)
    (dα₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) (cα₂ : ContinuousOn α₂ (Icc (-δ) δ))
    (h0W : α 0 ∈ W) (h0U : α 0 ∈ U) (h0U' : τ (α 0) ∈ U') (hp : PullsBackNear m m' τ (α 0))
    (hacc : α₂ 0 + christoffel m (α 0) (α₁ 0) (α₁ 0) = 0) :
    ∃ ρ > 0, ∃ β₁ β₂ : ℝ → E,
      (∀ s ∈ Icc (-ρ) ρ, HasDerivAt (τ ∘ α) (β₁ s) s) ∧
      (∀ s ∈ Icc (-ρ) ρ, HasDerivAt β₁ (β₂ s) s) ∧ ContinuousOn β₂ (Icc (-ρ) ρ) ∧
      β₁ 0 = fderiv ℝ τ (α 0) (α₁ 0) ∧
      β₂ 0 + christoffel m' (τ (α 0)) (β₁ 0) (β₁ 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1
    ((dα 0 h0).continuousAt.preimage_mem_nhds (hW.mem_nhds h0W))
  set ρ := min δ (r / 2)
  have hsub : Icc (-ρ) ρ ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hmem : MapsTo α (Icc (-ρ) ρ) W := fun s hs => hrW (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ τ) W := hτ.fderiv_of_isOpen hW (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ τ)) W := h1.fderiv_of_isOpen hW (by simp)
  have cα : ContinuousOn α (Icc (-ρ) ρ) := fun s hs =>
    (dα s (hsub hs)).continuousAt.continuousWithinAt
  have cα₁ : ContinuousOn α₁ (Icc (-ρ) ρ) := fun s hs =>
    (dα₁ s (hsub hs)).continuousAt.continuousWithinAt
  have dτ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt (fun r => fderiv ℝ τ (α r))
      (fderiv ℝ (fderiv ℝ τ) (α s) (α₁ s)) s := fun s hs =>
    (((h1.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hmem hs))).hasFDerivAt).comp_hasDerivAt s (dα s (hsub hs))
  refine ⟨ρ, lt_min hδ (half_pos hr), fun s => fderiv ℝ τ (α s) (α₁ s),
    fun s => fderiv ℝ (fderiv ℝ τ) (α s) (α₁ s) (α₁ s) + fderiv ℝ τ (α s) (α₂ s),
    fun s hs => (((hτ.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hmem hs))).hasFDerivAt).comp_hasDerivAt s (dα s (hsub hs)),
    fun s hs => (dτ s hs).clm_apply (dα₁ s (hsub hs)),
    ((((h2.continuousOn.comp cα hmem).clm_apply cα₁).clm_apply cα₁).add
      ((h1.continuousOn.comp cα hmem).clm_apply (cα₂.mono hsub))), rfl, ?_⟩
  have e := fderiv_christoffel hm hm' h0U h0U'
    ((hτ.contDiffAt (hW.mem_nhds h0W)).of_le (WithTop.coe_le_coe.2 le_top)) hp (α₁ 0) (α₁ 0)
  simp only
  rw [show α₂ 0 = -christoffel m (α 0) (α₁ 0) (α₁ 0) from eq_neg_of_add_eq_zero_left hacc,
    map_neg, e]
  abel

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The distance of the ends of a coordinate path of energy at most `(b - a) X` is at most
`(b - a) √X`. -/
theorem riemannianEDist_symm_le_of_energy_le {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {a b X : ℝ} (hab : a < b) {v v' : ℝ → E} (hmem : ∀ u ∈ Icc a b, v u ∈ e.target)
    (dv : ∀ u ∈ Icc a b, HasDerivAt v (v' u) u) (cv' : ContinuousOn v' (Icc a b))
    (hE : (∫ u in a..b, chartMetric g.inner e (v u) (v' u) (v' u)) ≤ (b - a) * X) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm (v a)) (e.symm (v b))) ≤
      ENNReal.ofReal ((b - a) * √X) := by
  rw [riemannianEDist_eq_sqrt g]
  have hG := isMetricOn_chartMetric g he
  have cv : ContinuousOn v (Icc a b) := fun u hu => (dv u hu).continuousAt.continuousWithinAt
  have cf : ContinuousOn (fun u => chartMetric g.inner e (v u) (v' u) (v' u)) (Icc a b) :=
    ((hG.contDiffOn.continuousOn.comp cv hmem).clm_apply cv').clm_apply cv'
  have hf0 : ∀ u ∈ Icc a b, 0 ≤ chartMetric g.inner e (v u) (v' u) (v' u) := fun u hu => by
    rcases eq_or_ne (v' u) 0 with h | h
    · simp [h]
    · exact (hG.pos _ (hmem u hu) _ h).le
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_right
    ((intervalIntegral.integral_nonneg hab.le hf0).trans hE) (sub_pos.2 hab)
  have hv : ContDiffOn ℝ 1 v (Icc a b) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun u hu => (dv u hu).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (cv'.congr fun u hu =>
        (dv u hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab u hu))⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ v) (Icc a b) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)).of_le
      (by simp)).comp (contMDiffOn_iff_contDiffOn.2 hv) fun u hu => hmem u hu
  refine (riemannianEDist_le_lintegral (fun x : M => g.inner x) hγ hab.le).trans ?_
  have hD : ∀ u ∈ Icc a b,
      g.inner (e.symm (v u)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ v) u 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ v) u 1) =
        chartMetric g.inner e (v u) (v' u) (v' u) := fun u hu => by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) v u (1 : ℝ) = v' u := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ v u 1 = v' u
      rw [(dv u hu).hasFDerivAt.fderiv]
      simp
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ v) u (1 : ℝ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (v u) (v' u) := by
      rw [mfderiv_comp u (mdifferentiableAt_atlas_symm he (hmem u hu))
        (mdifferentiableAt_iff_differentiableAt.2 (dv u hu).differentiableAt), ← h1]
      rfl
    exact (congrArg (fun z : TangentSpace 𝓘(ℝ, E) (e.symm (v u)) =>
      g.inner (e.symm (v u)) z z) h2).trans rfl
  rw [setLIntegral_congr_fun measurableSet_Icc fun u hu => by
    simp only [Function.comp_apply]; rw [hD u hu]]
  rw [← ofReal_integral_eq_lintegral_ofReal (cf.sqrt.integrableOn_Icc)
    (ae_of_all _ fun _ => Real.sqrt_nonneg _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη => ?_)
  set k := √X + η / (b - a) with hk
  have hk0 : 0 < k := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos hη (sub_pos.2 hab))
  have hif := cf.intervalIntegrable_of_Icc (μ := volume) hab.le
  calc ∫ u in a..b, √(chartMetric g.inner e (v u) (v' u) (v' u))
      ≤ ∫ u in a..b, (chartMetric g.inner e (v u) (v' u) (v' u) / k + k) / 2 :=
        intervalIntegral.integral_mono_on hab.le (cf.sqrt.intervalIntegrable_of_Icc hab.le)
          (((hif.div_const _).add intervalIntegrable_const).div_const _) fun u hu => by
          have h1 := Real.mul_self_sqrt (hf0 u hu)
          rw [le_div_iff₀ two_pos, div_add' _ _ _ hk0.ne', le_div_iff₀ hk0]
          nlinarith [sq_nonneg (√(chartMetric g.inner e (v u) (v' u) (v' u)) - k)]
    _ = ((∫ u in a..b, chartMetric g.inner e (v u) (v' u) (v' u)) / k + (b - a) * k) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hif.div_const _)
          intervalIntegrable_const, intervalIntegral.integral_div,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (b - a) * k := by
        have h2 : X / k ≤ k := by
          rw [div_le_iff₀ hk0, ← Real.mul_self_sqrt hX]
          have : √X ≤ k := le_add_of_nonneg_right (div_pos hη (sub_pos.2 hab)).le
          exact mul_self_le_mul_self (Real.sqrt_nonneg _) this
        have h3 := div_le_div_of_nonneg_right hE hk0.le
        rw [mul_div_assoc] at h3
        have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hab).le
        linarith
    _ = (b - a) * √X + η := by
        rw [hk, mul_add, mul_div_cancel₀ _ (sub_pos.2 hab).ne']

/-- **Upper support of the distance under a lower bound of the sectional curvature.** Let `c` be
a geodesic on `[0,1]` in an open set `O` with sectional curvature at least `-k ≤ 0`, read in the
charts around each time, and `α` a coordinate curve through `c t` with velocity `t w` and no
covariant acceleration at time `0`. The distance from `c 0` to its point at time `s` is at most
`t √(|c'|² + 2 s ⟨w, c'⟩ + s² (|w|² + k (|c'|² |w|² - ⟨w, c'⟩²) + ε))` for small `s`: only the
part of `w` normal to `c` sees the curvature. -/
theorem eventually_riemannianEDist_le_of_sectional_ge_normal {O : Set M} (hO : IsOpen O) {k : ℝ}
    (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
      LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hcO : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ O)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hte : c t ∈ e.source) {δ : ℝ} (hδ : 0 < δ) {α α₁ α₂ : ℝ → E} {w : E}
    (dα : ∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s)
    (dα₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) (cα₂ : ContinuousOn α₂ (Icc (-δ) δ))
    (hα : α 0 = e (c t)) (hα₁ : α₁ 0 = t • w)
    (hacc : α₂ 0 + christoffel (chartMetric g.inner e) (α 0) (α₁ 0) (α₁ 0) = 0)
    (hα0 : t = 0 → ∀ s, α s = α 0) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.riemannianEDist 𝓘(ℝ, E) (c 0) (e.symm (α s)) ≤
      ENNReal.ofReal (t * √(chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t)
        + 2 * s * chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t)
        + s ^ 2 * (chartMetric g.inner e (e (c t)) w w + k *
            (chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t) *
              chartMetric g.inner e (e (c t)) w w -
                chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t) ^ 2) + ε))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- a mesh fitting the charts
  choose f hf J hJ hmaps hgeo using fun p : Icc (0 : ℝ) 1 => hc p p.2
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := J) (fun p => (hgeo p).isOpen) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hJ ⟨x, hx⟩⟩
  suffices key : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ N * r → ∀ e ∈ atlas E M, c t ∈ e.source →
      ∀ δ > 0, ∀ α α₁ α₂ : ℝ → E, ∀ w : E,
      (∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s) → (∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) →
      ContinuousOn α₂ (Icc (-δ) δ) → α 0 = e (c t) → α₁ 0 = t • w →
      α₂ 0 + christoffel (chartMetric g.inner e) (α 0) (α₁ 0) (α₁ 0) = 0 →
      (t = 0 → ∀ s, α s = α 0) → ∀ ε > 0,
      ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.riemannianEDist 𝓘(ℝ, E) (c 0) (e.symm (α s)) ≤
        ENNReal.ofReal (t * √(chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t)
          + 2 * s * chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t)
          + s ^ 2 * (chartMetric g.inner e (e (c t)) w w + k *
              (chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t) *
                chartMetric g.inner e (e (c t)) w w -
                  chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t) ^ 2) + ε))) by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / r)
    exact key N t ht (ht.2.trans ((div_le_iff₀ hr).1 hN)) e he hte δ hδ α α₁ α₂ w dα dα₁ cα₂ hα
      hα₁ hacc hα0 ε hε
  intro N
  induction N with
  | zero =>
    intro t ht ht0 e he hte δ hδ α α₁ α₂ w _ _ _ hα _ _ hα0 ε _
    obtain rfl : t = 0 := le_antisymm (by simpa using ht0) ht.1
    refine Eventually.of_forall fun s => ?_
    rw [hα0 rfl s, hα, e.left_inv hte, Manifold.riemannianEDist_self]
    exact zero_le
  | succ N ih =>
    intro t ht htN e he hte δ hδ α α₁ α₂ w dα dα₁ cα₂ hα hα₁ hacc hα0 ε hε
    by_cases hle : t ≤ N * r
    · exact ih t ht hle e he hte δ hδ α α₁ α₂ w dα dα₁ cα₂ hα hα₁ hacc hα0 ε hε
    set a := (N : ℝ) * r with ha
    have hat : a < t := not_le.1 hle
    have ha0 : 0 ≤ a := by positivity
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hat.le.trans ht.2⟩
    obtain ⟨p, hp⟩ := hball ((a + t) / 2) ⟨by linarith, by linarith [ht.2]⟩
    have hlen : t - a ≤ r := by
      rw [ha] at hat ⊢
      push_cast at htN
      linarith
    have hI : Ioo ((a + t) / 2 - r) ((a + t) / 2 + r) ⊆ J p := by
      rw [← Real.ball_eq_Ioo]
      exact hp
    set G := chartMetric g.inner (f p) with hG'
    have hfp := hf p
    have hG : IsMetricOn G (f p).target := isMetricOn_chartMetric g hfp
    have hgI := (hgeo p).mono isOpen_Ioo hI
    have htI : t ∈ Ioo ((a + t) / 2 - r) ((a + t) / 2 + r) := ⟨by linarith, by linarith⟩
    have haI' : a ∈ Ioo ((a + t) / 2 - r) ((a + t) / 2 + r) := ⟨by linarith, by linarith⟩
    have hsubI : Icc a t ⊆ Ioo ((a + t) / 2 - r) ((a + t) / 2 + r) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htp : c t ∈ (f p).source := hmaps p (hI htI)
    have hap : c a ∈ (f p).source := hmaps p (hI haI')
    -- the curve at `t` and its data in the chart of the piece
    set τ := f p ∘ e.symm with hτ'
    have hsrc : (e.symm ≫ₕ f p).source = e.target ∩ e.symm ⁻¹' (f p).source := rfl
    have hW : IsOpen (e.target ∩ e.symm ⁻¹' (f p).source) := hsrc ▸ (e.symm ≫ₕ f p).open_source
    have hτW : ContDiffOn ℝ ∞ τ (e.target ∩ e.symm ⁻¹' (f p).source) := fun y hy =>
      (contDiffAt_transition he hfp hy.1 hy.2).contDiffWithinAt
    have h0 : α 0 ∈ e.target ∩ e.symm ⁻¹' (f p).source :=
      ⟨hα ▸ e.map_source hte, by rw [mem_preimage, hα, e.left_inv hte]; exact htp⟩
    have hpb := pullsBackNear_chartMetric g he hfp h0.1 h0.2
    have hτ0 : τ (α 0) = (f p) (c t) := by simp [hτ', hα, e.left_inv hte]
    obtain ⟨ρ, hρ, β₁, β₂, dβ, dβ₁, cβ₂, hβ₁, hβacc⟩ :=
      exists_secondOrder_comp (isMetricOn_chartMetric g he) hG hW hτW hδ dα dα₁ cα₂ h0 h0.1
        (hτ0 ▸ (f p).map_source htp) hpb hacc
    set A := fderiv ℝ τ (α 0) with hA
    have hcT : HasDerivAt (f p ∘ c) (deriv (f p ∘ c) t) t := hgI.hasDerivAt t htI
    have heT : A (deriv (e ∘ c) t) = deriv (f p ∘ c) t := by
      -- near `t` the curve lies in both charts
      have hτ2 : ContDiffAt ℝ ∞ (e ∘ (f p).symm) (f p (c t)) :=
        contDiffAt_transition hfp he ((f p).map_source htp) (by rwa [(f p).left_inv htp])
      have hcc : ∀ᶠ u in 𝓝 t, c u = (f p).symm ((f p ∘ c) u) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds htI) fun u hu =>
          ((f p).left_inv (hmaps p (hI hu))).symm
      have hce : ∀ᶠ u in 𝓝 t, c u ∈ e.source := by
        have hcont : ContinuousAt c t :=
          (((f p).symm.continuousAt (by simpa using (f p).map_source htp)).comp
            hcT.continuousAt).congr (hcc.mono fun u hu => hu.symm)
        exact hcont.preimage_mem_nhds (e.open_source.mem_nhds hte)
      have hd : HasDerivAt (e ∘ c) (fderiv ℝ (e ∘ (f p).symm) (f p (c t)) (deriv (f p ∘ c) t)) t :=
        ((hτ2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hcT).congr_of_eventuallyEq
          (hcc.mono fun u hu =>
            show (e ∘ c) u = ((e ∘ (f p).symm) ∘ (f p ∘ c)) u from congrArg e hu)
      have hd2 : HasDerivAt (f p ∘ c) (A (deriv (e ∘ c) t)) t := by
        refine (((hτW.differentiableOn (by simp)).differentiableAt
          (hW.mem_nhds h0)).hasFDerivAt.comp_hasDerivAt_of_eq t hd.differentiableAt.hasDerivAt
          (by simp [hα])).congr_of_eventuallyEq ?_
        exact hce.mono fun u hu => by simp [hτ', e.left_inv hu]
      exact hd2.unique hcT
    -- the parallel field along the piece
    obtain ⟨l, hl, hlr⟩ := exists_between (show 0 < r - (t - a) / 2 by linarith)
    obtain ⟨P, hP0, hP⟩ := hgI.exists_isParallelAlong hG
      (a := a - l) (b := t + l) (by linarith)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩) t (ContinuousLinearMap.id ℝ E)
    set W : ℝ → E := fun u => P u (A w) with hWdef
    have hgK := hgI.mono (J' := Ioo (a - l) (t + l)) isOpen_Ioo fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsubK : Icc a t ⊆ Ioo (a - l) (t + l) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have haK := hsubK (left_mem_Icc.2 hat.le)
    have htK := hsubK (right_mem_Icc.2 hat.le)
    set T : ℝ → E := deriv (f p ∘ c) with hT
    have hWt : W t = A w := by simp [hWdef, hP0]
    -- the curve at the cut `a`
    set y := f p (c a) with hy
    set V := a • W a with hV
    set κ := christoffel G y V V with hκ
    set μ : ℝ → E := fun s => y + s • V - (s ^ 2 / 2) • κ with hμ
    have dμ : ∀ s, HasDerivAt μ (V - s • κ) s := fun s =>
      ((((hasDerivAt_id s).smul_const V).const_add y).sub
        (((hasDerivAt_pow 2 s).div_const 2).smul_const κ)).congr_deriv (by simp)
    have dμ₁ : ∀ s : ℝ, HasDerivAt (fun s => V - s • κ) (-κ) s := fun s =>
      (((hasDerivAt_id s).smul_const κ).const_sub V).congr_deriv (by simp)
    set Q := G (f p (c t)) (A w) (A w) with hQ
    set S := G (f p (c t)) (A w) (T t) with hS
    set L := G (f p (c t)) (T t) (T t) with hL
    have hconst : ∀ u ∈ Icc a t, G (f p (c u)) (W u) (W u) = Q ∧
        G (f p (c u)) (W u) (T u) = S ∧ G (f p (c u)) (T u) (T u) = L := fun u hu => by
      have h1 := hP.apply_eq hgK hG isPreconnected_Ioo (hsubK hu) htK (A w) (A w)
      have h2 := hP.apply_deriv_eq hgK hG isPreconnected_Ioo (hsubK hu) htK (A w)
      have h3 := hgK.speed_eq hG isPreconnected_Ioo (hsubK hu) htK
      simp only [hP0, ContinuousLinearMap.id_apply, Function.comp_apply] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hB := ih a haI le_rfl (f p) hfp hap 1 one_pos μ (fun s => V - s • κ) (fun _ => -κ) (W a)
      (fun s _ => dμ s) (fun s _ => dμ₁ s) continuousOn_const (by simp [hμ, hy])
      (by simp [hV]) (by simp [hμ, hκ, hG'])
      (fun h0 s => by simp [hμ, hκ, hV, h0, ← christoffelCLM_apply]) ε hε
    simp only [← hG', ← hT, (hconst a (left_mem_Icc.2 hat.le)).1,
      (hconst a (left_mem_Icc.2 hat.le)).2.1, (hconst a (left_mem_Icc.2 hat.le)).2.2] at hB
    -- the varied piece
    have hGO : IsMetricOn G ((f p).target ∩ (f p).symm ⁻¹' O) :=
      ⟨(f p).isOpen_inter_preimage_symm hO, hG.contDiffOn.mono inter_subset_left, hG.symm,
        fun z hz => hG.pos z hz.1⟩
    have hmain := hGO.eventually_exists_curve hk (fun z hz => hK _ hfp z hz.1 hz.2) hat
      (δ := min ρ 1) (lt_min hρ one_pos) (c := f p ∘ c) (T := T) (W := W)
      (fun u hu => ⟨hgK.mem u (hsubK hu), by
        rw [mem_preimage, Function.comp_apply, (f p).left_inv (hmaps p (hI (hsubI hu)))]
        exact hcO u ⟨ha0.trans hu.1, hu.2.trans ht.2⟩⟩)
      (fun u hu => hgK.hasDerivAt u (hsubK hu))
      (fun u hu => hgK.hasDerivAt_deriv u (hsubK hu))
      (fun u hu => hP.hasDerivAt_apply (hsubK hu) (A w))
      (α := μ) (α₁ := fun s => V - s • κ) (α₂ := fun _ => -κ)
      (β := τ ∘ α) (β₁ := β₁) (β₂ := β₂)
      (fun s _ => dμ s) (fun s _ => dμ₁ s) continuousOn_const
      (fun s hs => dβ s (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs))
      (fun s hs => dβ₁ s (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs))
      (cβ₂.mono (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
      (by simp [hμ, hy]) (by simp [hV]) (by simpa using hτ0)
      (by rw [hβ₁, hα₁, map_smul, hWt]) (mul_pos (sub_pos.2 hat) hε)
    have hin : ∀ᶠ s in 𝓝 (0 : ℝ), α s ∈ e.target ∩ e.symm ⁻¹' (f p).source :=
      (dα 0 ⟨by linarith, hδ.le⟩).continuousAt.preimage_mem_nhds (hW.mem_nhds h0)
    filter_upwards [hB, hmain, hin] with s h1 h2 h3
    obtain ⟨v, v', hva, hvb, hvU, hdv, hcv', hE⟩ := h2
    -- the energy of the piece
    have hX : (∫ u in a..t, G (v u) (v' u) (v' u)) ≤
        (t - a) * (L + 2 * s * S + s ^ 2 * (Q + k * (L * Q - S ^ 2) + ε)) := by
      have i1 : (∫ u in a..t, G (f p (c u)) (T u) (T u)) = (t - a) * L := by
        rw [intervalIntegral.integral_congr (g := fun _ => L) fun u hu => (hconst u (by
          rwa [uIcc_of_le hat.le] at hu)).2.2, intervalIntegral.integral_const, smul_eq_mul]
      have i2 : (∫ u in a..t, G (f p (c u)) (W u) (W u) +
          k * (u ^ 2 * (G (f p (c u)) (T u) (T u) * G (f p (c u)) (W u) (W u) -
            G (f p (c u)) (T u) (W u) ^ 2))) ≤ (t - a) * (Q + k * (L * Q - S ^ 2)) := by
        have htt := (f p).map_source htp
        have hnn : ∀ v : E, 0 ≤ G (f p (c t)) v v := fun v => by
          rcases eq_or_ne v 0 with rfl | h
          · simp
          · exact (hG.pos _ htt v h).le
        -- the Gram determinant of the velocity and the field
        have hL0 : 0 ≤ L * Q - S ^ 2 := by
          rcases eq_or_ne (A w) 0 with h0 | h0
          · simp [hS, hQ, h0]
          · have h1 := hnn (Q • T t - S • A w)
            simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
              hG.symm (f p (c t)) (T t) (A w), ← hL, ← hS, ← hQ] at h1
            have hQ0 : 0 < Q := hG.pos _ htt _ h0
            exact (mul_nonneg_iff_of_pos_left hQ0).1 (by linarith)
        rw [intervalIntegral.integral_congr (g := fun u => Q + k * (u ^ 2 * (L * Q - S ^ 2)))
          fun u hu => by
            rw [uIcc_of_le hat.le] at hu
            simp only [hG.symm _ (T u) (W u), (hconst u hu).1, (hconst u hu).2.1,
              (hconst u hu).2.2]]
        refine (intervalIntegral.integral_mono_on hat.le
          (Continuous.intervalIntegrable (by fun_prop)
          _ _) intervalIntegrable_const fun u hu => ?_).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul])
        have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ (ha0.trans hu.1) (hu.2.trans ht.2)
        have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL0 hu2) hk
        linarith
      have ea : (-κ + christoffel G ((f p ∘ c) a) (V - (0 : ℝ) • κ) (V - (0 : ℝ) • κ)) = 0 := by
        simp [hκ, hy]
      have eb : β₂ 0 + christoffel G ((f p ∘ c) t) (β₁ 0) (β₁ 0) = 0 := by
        rw [Function.comp_apply, ← hτ0]
        exact hβacc
      rw [ea, eb] at hE
      simp only [Function.comp_apply, i1, map_zero, zero_apply,
        (hconst t (right_mem_Icc.2 hat.le)).2.1, (hconst a (left_mem_Icc.2 hat.le)).2.1] at hE
      have := mul_le_mul_of_nonneg_left i2 (sq_nonneg s)
      linarith
    have h4 := riemannianEDist_symm_le_of_energy_le g hfp hat (fun u hu => (hvU u hu).1) hdv hcv' hX
    rw [hva, hvb, show (f p).symm ((τ ∘ α) s) = e.symm (α s) from (f p).left_inv h3.2] at h4
    refine (Manifold.riemannianEDist_triangle).trans ((add_le_add h1 h4).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg ha0 (Real.sqrt_nonneg _))
      (mul_nonneg (sub_pos.2 hat).le (Real.sqrt_nonneg _)), ← add_mul, add_sub_cancel]
    have e1 : ∀ x y : E, G (f p (c t)) (A x) (A y) = chartMetric g.inner e (e (c t)) x y :=
      fun x y => by rw [← hα, ← hτ0]; exact (hpb.self_of_nhds x y).symm
    rw [hL, hS, hQ, ← heT, e1, e1, e1]

/-- **Upper support of the distance under a lower bound of the sectional curvature.** Let `c` be
a geodesic on `[0,1]` in an open set `O` with sectional curvature at least `-k ≤ 0`, read in the
charts around each time, and `α` a coordinate curve through `c t` with velocity `t w` and no
covariant acceleration at time `0`. The distance from `c 0` to its point at time `s` is at most
`t √(|c'|² + 2 s ⟨w, c'⟩ + s² ((1 + k |c'|²) |w|² + ε))` for small `s`. -/
theorem eventually_riemannianEDist_le_of_sectional_ge {O : Set M} (hO : IsOpen O) {k : ℝ}
    (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
      LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hcO : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ O)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hte : c t ∈ e.source) {δ : ℝ} (hδ : 0 < δ) {α α₁ α₂ : ℝ → E} {w : E}
    (dα : ∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s)
    (dα₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) (cα₂ : ContinuousOn α₂ (Icc (-δ) δ))
    (hα : α 0 = e (c t)) (hα₁ : α₁ 0 = t • w)
    (hacc : α₂ 0 + christoffel (chartMetric g.inner e) (α 0) (α₁ 0) (α₁ 0) = 0)
    (hα0 : t = 0 → ∀ s, α s = α 0) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.riemannianEDist 𝓘(ℝ, E) (c 0) (e.symm (α s)) ≤
      ENNReal.ofReal (t * √(chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t)
        + 2 * s * chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t)
        + s ^ 2 * ((1 + k * chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t)) *
            chartMetric g.inner e (e (c t)) w w + ε))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (eventually_riemannianEDist_le_of_sectional_ge_normal g hO hk hK hcO hc ht he hte hδ dα
    dα₁ cα₂ hα hα₁ hacc hα0 hε).mono fun s hs => hs.trans ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ht.1)
  linarith [mul_nonneg (sq_nonneg s) (mul_nonneg hk
    (sq_nonneg (chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t))))]

/-- **Upper support of the distance under non-negative sectional curvature.** Let `c` be a
geodesic on `[0,1]`, read in the charts around each time, and `α` a coordinate curve through `c t`
with velocity `t w` and no covariant acceleration at time `0`. The distance from `c 0` to its
point at time `s` is at most `t √(|c'|² + 2 s ⟨w, c'⟩ + s² (|w|² + ε))` for small `s`. -/
theorem eventually_riemannianEDist_le_of_sectional_nonneg
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hte : c t ∈ e.source) {δ : ℝ} (hδ : 0 < δ) {α α₁ α₂ : ℝ → E} {w : E}
    (dα : ∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s)
    (dα₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) (cα₂ : ContinuousOn α₂ (Icc (-δ) δ))
    (hα : α 0 = e (c t)) (hα₁ : α₁ 0 = t • w)
    (hacc : α₂ 0 + christoffel (chartMetric g.inner e) (α 0) (α₁ 0) (α₁ 0) = 0)
    (hα0 : t = 0 → ∀ s, α s = α 0) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.riemannianEDist 𝓘(ℝ, E) (c 0) (e.symm (α s)) ≤
      ENNReal.ofReal (t * √(chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t)
        + 2 * s * chartMetric g.inner e (e (c t)) w (deriv (e ∘ c) t)
        + s ^ 2 * (chartMetric g.inner e (e (c t)) w w + ε))) := by
  simpa using eventually_riemannianEDist_le_of_sectional_ge g isOpen_univ le_rfl
    (fun e he y hy _ u v huv => by simpa using hK e he y hy u v huv) (fun u _ => mem_univ (c u))
    hc ht he hte hδ dα dα₁ cα₂ hα hα₁ hacc hα0 hε

end Riemannian

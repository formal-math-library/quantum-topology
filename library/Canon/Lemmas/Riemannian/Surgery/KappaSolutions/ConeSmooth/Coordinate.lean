/-
Functions that are quadratic along geodesics.
-/
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Canon.Lemmas.Riemannian.Coordinate.SecondBianchi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Functions with `f'' = |γ'|²` along every short geodesic

On a metric cone half the squared distance to the vertex satisfies this, by the law of cosines.

* `Riemannian.IsQuadraticAlongGeodesics g U f`: on each geodesic segment in `U`, the function `f`
  interpolates its end values less `t (1 - t) / 2` times the squared speed.
* `Riemannian.IsQuadraticAlongGeodesics.exists_expansion`: in geodesic coordinates `f` is a linear
  function plus half the squared length.
* `Riemannian.IsQuadraticAlongGeodesics.contDiffOn`: so `f` is smooth.
* `Riemannian.IsQuadraticAlongGeodesics.fderiv_fderiv`: its Hessian is the metric.
* `Riemannian.fderiv_curvature_eq_zero`: the curvature annihilates the differential of a function
  whose Hessian is a constant multiple of the metric.
-/

open Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ} {y : E}

/-- Along each geodesic segment in `U` the function `f` is the interpolation of its end values
less `t (1 - t) / 2` times the squared speed. -/
def IsQuadraticAlongGeodesics (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (f : E → ℝ) : Prop :=
  ∀ c J, IsGeodesicOn g U c J → IsPreconnected J → Icc (0 : ℝ) 1 ⊆ J → ∀ t ∈ Icc (0 : ℝ) 1,
    f (c t) = (1 - t) * f (c 0) + t * f (c 1) -
      t * (1 - t) / 2 * g (c 0) (deriv c 0) (deriv c 0)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the time-one map at a pair `(z, 0)` is the sum. -/
theorem hasFDerivAt_exp {p : E} {r : ℝ} {X : E × E → E}
    (hX : ContDiffOn ℝ ∞ X (ball p r ×ˢ ball 0 r))
    (h : ∀ z ∈ ball p r, z ∈ U ∧ X (z, 0) = z ∧ ∀ w ∈ ball (0 : E) (r / 2),
      IsGeodesicOn g U (fun t : ℝ => X (z, t • w)) (Ioo (-1) 2) ∧
        deriv (fun t : ℝ => X (z, t • w)) 0 = w)
    {z : E} (hz : z ∈ ball p r) :
    HasFDerivAt X (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (z, 0) := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  have hd : HasFDerivAt X (fderiv ℝ X (z, 0)) (z, 0) :=
    ((hX.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show ((z, 0) : E × E) ∈ ball p r ×ˢ ball 0 r from ⟨hz, mem_ball_self hr⟩))).differentiableAt
        (by simp)).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ab => ?_)
  obtain ⟨a, b⟩ := ab
  have h1 : fderiv ℝ X (z, 0) (a, 0) = a := by
    have e1 : HasFDerivAt (fun v : E => X (v, 0))
        ((fderiv ℝ X (z, 0)).comp (ContinuousLinearMap.inl ℝ E E)) z := by
      have := hd.comp (f := fun v : E => (v, (0 : E))) z (hasFDerivAt_prodMk_left z (0 : E))
      exact this
    have e2 : HasFDerivAt (fun v : E => X (v, 0)) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hz) fun v hv => (h v hv).2.1)
    simpa using congrArg (fun L : E →L[ℝ] E => L a) (e1.unique e2)
  have h2 : ∀ w ∈ ball (0 : E) (r / 2), fderiv ℝ X (z, 0) (0, w) = w := fun w hw => by
    have e : HasDerivAt (fun t : ℝ => ((z, t • w) : E × E)) ((0 : E), w) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have hd' : HasFDerivAt X (fderiv ℝ X (z, 0)) ((fun t : ℝ => ((z, t • w) : E × E)) 0) := by
      simpa using hd
    have := (hd'.comp_hasDerivAt 0 e).deriv
    rw [Function.comp_def, ((h z hz).2.2 w hw).2] at this
    exact this.symm
  have h3 : fderiv ℝ X (z, 0) (0, b) = b := by
    set s : ℝ := r / 4 / (‖b‖ + 1) with hs
    have hs0 : 0 < s := by positivity
    have := h2 (s • b) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg b])
    rw [show ((0 : E), s • b) = s • ((0 : E), b) by simp, map_smul] at this
    exact smul_right_injective E hs0.ne' this
  rw [show ((a, b) : E × E) = (a, 0) + (0, b) by simp, map_add, map_add, h1, h3]
  simp

namespace IsQuadraticAlongGeodesics

/-- The quadratic expansion at one point: in geodesic coordinates `f` is a linear function plus
half the squared length. -/
theorem exists_expansion (hq : IsQuadraticAlongGeodesics g U f) (hg : IsMetricOn g U)
    (hf : ContinuousOn f U) (hy : y ∈ U) :
    ∃ δ > (0 : ℝ), ∃ (X : E → E) (L : E →L[ℝ] ℝ), X 0 = y ∧ ContDiffAt ℝ ∞ X 0 ∧
      HasFDerivAt X (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ w ∈ ball (0 : E) δ,
        IsGeodesicOn g U (fun t : ℝ => X (t • w)) (Ioo (-1) 2) ∧
        deriv (fun t : ℝ => X (t • w)) 0 = w ∧
        f (X w) = f y + L w + g y w w / 2 := by
  obtain ⟨r, X, Lg, hE⟩ := exists_isExpNear hg hy
  have hr : 0 < r := hE.pos
  have hX := hE.contDiffOn
  have h : ∀ z ∈ ball y r, z ∈ U ∧ X (z, 0) = z ∧ ∀ w ∈ ball (0 : E) (r / 2),
      IsGeodesicOn g U (fun t : ℝ => X (z, t • w)) (Ioo (-1) 2) ∧
        deriv (fun t : ℝ => X (z, t • w)) 0 = w := fun z hz =>
    ⟨hE.ball_subset hz, hE.map_zero z hz, fun w hw => ⟨(hE.geodesic z hz w).mono isOpen_Ioo
      fun t ht => by
        rw [mem_ball_zero_iff] at hw
        show t • w ∈ ball (0 : E) r
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        have : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
        nlinarith [norm_nonneg w],
      hE.deriv_zero z hz w⟩⟩
  obtain ⟨-, hX0, hgeo⟩ := h y (mem_ball_self hr)
  have hIcc : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hquad : ∀ z ∈ ball y r, ∀ w ∈ ball (0 : E) (r / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      f (X (z, t • w)) = (1 - t) * f z + t * f (X (z, w)) - t * (1 - t) / 2 * g z w w := by
    intro z hz w hw t ht
    obtain ⟨hc, hd⟩ := (h z hz).2.2 w hw
    have := hq _ _ hc isPreconnected_Ioo hIcc t ht
    rwa [hd, zero_smul, one_smul, (h z hz).2.1] at this
  set k : E → ℝ := fun w => f (X (y, w)) - f y - g y w w / 2 with hk
  -- `k` is positively homogeneous
  have hhom : ∀ w ∈ ball (0 : E) (r / 2), ∀ t ∈ Icc (0 : ℝ) 1, k (t • w) = t * k w := by
    intro w hw t ht
    simp only [hk, hquad y (mem_ball_self hr) w hw t ht, map_smul, smul_apply,
      smul_eq_mul]
    ring
  have hsub : ∀ w ∈ ball (0 : E) (r / 2), X (y, w) ∈ U := fun w hw => by
    simpa using (hgeo w hw).1.mem 1 ⟨by norm_num, by norm_num⟩
  have hkc : ContinuousOn k (ball (0 : E) (r / 2)) := by
    refine ((hf.comp ?_ hsub).sub continuousOn_const).sub ?_
    · exact hX.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun w hw =>
        ⟨mem_ball_self hr, ball_subset_ball (by linarith) hw⟩
    · exact ((((g y).continuous).clm_apply continuous_id).div_const 2).continuousOn
  -- the inverse of the geodesic coordinates at `y`
  set ψ : E → E := fun w => X (y, w) with hψ
  have hD := hasFDerivAt_exp hX h (mem_ball_self hr)
  have hψd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    refine (hD.comp 0 (hasFDerivAt_prodMk_right y (0 : E))).congr_fderiv ?_
    ext v
    simp
  have hψc : ContDiffAt ℝ ∞ ψ 0 :=
    (hX.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show ((y, 0) : E × E) ∈ ball y r ×ˢ ball 0 r from ⟨mem_ball_self hr, mem_ball_self hr⟩))).comp
        0 (contDiffAt_const.prodMk contDiffAt_id)
  set Φ := hψc.toOpenPartialHomeomorph ψ hψd (by simp) with hΦ
  have hΦcoe : (Φ : E → E) = ψ := hψc.toOpenPartialHomeomorph_coe hψd (by simp)
  have h0Φ : (0 : E) ∈ Φ.source := hψc.mem_toOpenPartialHomeomorph_source hψd (by simp)
  have hψ0 : ψ 0 = y := hX0
  have hΦy : y ∈ Φ.target := by simpa [hΦcoe, hψ0] using Φ.map_source h0Φ
  have hΦ0 : Φ.symm y = 0 := by
    rw [← hψ0, ← hΦcoe]
    exact Φ.left_inv h0Φ
  have hΦd : HasFDerivAt Φ.symm
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E) y := by
    refine Φ.hasFDerivAt_symm hΦy ?_
    rw [hΦ0, hΦcoe]
    exact hψd
  -- midpoints
  have hmid : ∀ u ∈ ball (0 : E) (r / 8), ∀ v ∈ ball (0 : E) (r / 8),
      k ((2 : ℝ)⁻¹ • (u + v)) = (k u + k v) / 2 := by
    intro u hu v hv
    rw [mem_ball_zero_iff] at hu hv
    have hvu : ‖v - u‖ < r / 4 := by linarith [norm_sub_le v u]
    -- the points `X (X (y, s u), a s (v - u))` and their velocities at `s = 0`
    have hb : HasDerivAt (fun s : ℝ => X (y, s • u)) u 0 := by
      have e : HasDerivAt (fun s : ℝ => ((y, s • u) : E × E)) ((0 : E), u) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) y).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const u)
      have hD' : HasFDerivAt X (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
          ((fun s : ℝ => ((y, s • u) : E × E)) 0) := by simpa using hD
      simpa [Function.comp_def] using hD'.comp_hasDerivAt 0 e
    have he : ∀ a : ℝ, HasDerivAt (fun s : ℝ => X (X (y, s • u), (s * a) • (v - u)))
        (u + a • (v - u)) 0 := fun a => by
      have e : HasDerivAt (fun s : ℝ => ((X (y, s • u), (s * a) • (v - u)) : E × E))
          (u, a • (v - u)) 0 := by
        have e2 : HasDerivAt (fun s : ℝ => (s * a) • (v - u)) (a • (v - u)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).smul_const (v - u)
        exact hb.prodMk e2
      have hD' : HasFDerivAt X (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
          ((fun s : ℝ => ((X (y, s • u), (s * a) • (v - u)) : E × E)) 0) := by
        simpa [hX0] using hD
      simpa [Function.comp_def] using hD'.comp_hasDerivAt 0 e
    -- their geodesic coordinates, divided by `s`
    have hlim : ∀ a ∈ Icc (0 : ℝ) 1, ∃ q : ℝ → E, Tendsto q (𝓝[>] 0) (𝓝 (u + a • (v - u))) ∧
        Tendsto (fun s => k (q s)) (𝓝[>] 0) (𝓝 (k (u + a • (v - u)))) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), f (X (X (y, s • u), (s * a) • (v - u))) =
          f y + s * k (q s) + s ^ 2 * g y (q s) (q s) / 2 := by
      intro a ha
      set e : ℝ → E := fun s => X (X (y, s • u), (s * a) • (v - u)) with hedef
      have he0 : e 0 = y := by simp [hedef, hX0]
      set q : ℝ → E := fun s => s⁻¹ • Φ.symm (e s)
      have hq1 : Tendsto q (𝓝[>] 0) (𝓝 (u + a • (v - u))) := by
        have hd : HasDerivAt (fun s => Φ.symm (e s)) (u + a • (v - u)) 0 := by
          have hΦ' : HasFDerivAt Φ.symm
              ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E) (e 0) := by
            rw [he0]; exact hΦd
          simpa [Function.comp_def] using hΦ'.comp_hasDerivAt 0 (he a)
        simpa [q, he0, hΦ0] using hd.tendsto_slope_zero_right
      have hmem : u + a • (v - u) ∈ ball (0 : E) (r / 2) := by
        rw [mem_ball_zero_iff]
        calc ‖u + a • (v - u)‖ ≤ ‖u‖ + ‖a • (v - u)‖ := norm_add_le _ _
          _ ≤ ‖u‖ + ‖v - u‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
              gcongr
              exact mul_le_of_le_one_left (norm_nonneg _) ha.2
          _ < r / 2 := by linarith
      refine ⟨q, hq1, ((hkc.continuousAt (isOpen_ball.mem_nhds hmem)).tendsto.comp hq1), ?_⟩
      have het : ∀ᶠ s in 𝓝[>] (0 : ℝ), e s ∈ Φ.target :=
        ((he a).continuousAt.eventually (Φ.open_target.mem_nhds (show e 0 ∈ Φ.target by rw [he0]; exact hΦy))).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hq1.eventually (isOpen_ball.mem_nhds hmem), het, self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))]
        with s hsq hst hs hs1
      have hs0 : (0 : ℝ) < s := hs
      have e1 : X (y, s • q s) = e s := by
        have := Φ.right_inv hst
        rw [hΦcoe] at this
        simpa [q, hψ, smul_smul, mul_inv_cancel₀ hs0.ne'] using this
      have e2 := hhom _ hsq s ⟨hs0.le, hs1⟩
      simp only [hk] at e2
      rw [e1] at e2
      simp only [map_smul, smul_apply, smul_eq_mul] at e2
      simp only [hk]
      linear_combination e2
    obtain ⟨q₀, hq₀, hk₀, he₀⟩ := hlim 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨q₁, hq₁, hk₁, he₁⟩ := hlim 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨q₂, hq₂, hk₂, he₂⟩ := hlim (2⁻¹) ⟨by norm_num, by norm_num⟩
    rw [zero_smul, add_zero] at hk₀ hq₀
    rw [one_smul, add_sub_cancel] at hk₁ hq₁
    rw [show u + (2 : ℝ)⁻¹ • (v - u) = (2 : ℝ)⁻¹ • (u + v) by module] at hk₂ hq₂
    have hgc : Continuous fun w : E => g y w w := (g y).continuous.clm_apply continuous_id
    have hz : ContinuousAt (fun s : ℝ => g (X (y, s • u)) (v - u) (v - u)) 0 := by
      have h1 : ContinuousAt g (X (y, (0 : ℝ) • u)) := by
        simpa [hX0] using (hg.contDiffAt hy).continuousAt
      exact ((h1.comp (f := fun s : ℝ => X (y, s • u)) hb.continuousAt).clm_apply
        continuousAt_const).clm_apply continuousAt_const
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        X (y, s • u) ∈ ball y r ∧ s • (v - u) ∈ ball (0 : E) (r / 2) ∧ 0 < s := by
      refine (Eventually.and ?_ (Eventually.and ?_ self_mem_nhdsWithin))
      · exact (hb.continuousAt.eventually (isOpen_ball.mem_nhds
          (show X (y, (0 : ℝ) • u) ∈ ball y r by rw [zero_smul, hX0]; exact mem_ball_self hr))).filter_mono
          nhdsWithin_le_nhds
      · refine ((continuous_id.smul continuous_const).continuousAt.eventually
          (isOpen_ball.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
        simpa using half_pos hr
    have key : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        k (q₂ s) - (k (q₀ s) + k (q₁ s)) / 2 =
          s * ((g y (q₀ s) (q₀ s) + g y (q₁ s) (q₁ s)) / 4 - g y (q₂ s) (q₂ s) / 2 -
            g (X (y, s • u)) (v - u) (v - u) / 8) := by
      filter_upwards [hsmall, he₀, he₁, he₂] with s ⟨hzs, hws, hs⟩ e₀ e₁ e₂
      have := hquad _ hzs _ hws 2⁻¹ ⟨by norm_num, by norm_num⟩
      rw [smul_smul, mul_comm (2 : ℝ)⁻¹ s] at this
      rw [mul_zero, zero_smul, (h _ hzs).2.1] at e₀
      rw [mul_one] at e₁
      simp only [map_smul, smul_apply, smul_eq_mul] at this
      rw [e₀, e₁, e₂] at this
      refine mul_left_cancel₀ hs.ne' ?_
      linear_combination this
    have hL : Tendsto (fun s => k (q₂ s) - (k (q₀ s) + k (q₁ s)) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine Tendsto.congr' (key.mono fun s hs => hs.symm) ?_
      have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have := hs0.mul
        (((((hgc.tendsto _).comp hq₀).add ((hgc.tendsto _).comp hq₁)).div_const 4).sub
          (((hgc.tendsto _).comp hq₂).div_const 2) |>.sub
          ((hz.tendsto.mono_left nhdsWithin_le_nhds).div_const 8))
      simpa using this
    have := tendsto_nhds_unique ((hk₂.sub ((hk₀.add hk₁).div_const 2))) hL
    linarith
  have hk0 : k 0 = 0 := by simp [hk, hX0]
  -- extend to a linear map
  set δ := r / 8
  have hδ : 0 < δ := by positivity
  have hball : ∀ {w : E}, w ∈ ball (0 : E) δ → w ∈ ball (0 : E) (r / 2) := fun hw =>
    ball_subset_ball (show r / 8 ≤ r / 2 by linarith) hw
  set σ : E → ℝ := fun w => δ / 2 / (‖w‖ + 1) with hσ
  have hσ0 : ∀ w, 0 < σ w := fun w => by positivity
  have hσm : ∀ w, σ w • w ∈ ball (0 : E) δ := fun w => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hσ0 w), hσ,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  set K : E → ℝ := fun w => k (σ w • w) / σ w with hKdef
  have hK : ∀ (w : E) (a : ℝ), 0 < a → a • w ∈ ball (0 : E) δ → k (a • w) = a * K w := by
    intro w a ha haw
    rcases le_total a (σ w) with hle | hle
    · have := hhom _ (hball (hσm w)) (a / σ w) ⟨by positivity, (div_le_one (hσ0 w)).2 hle⟩
      rw [smul_smul, div_mul_cancel₀ _ (hσ0 w).ne'] at this
      rw [this, hKdef]
      ring
    · have := hhom _ (hball haw) (σ w / a) ⟨by positivity, (div_le_one ha).2 hle⟩
      rw [smul_smul, div_mul_cancel₀ _ ha.ne'] at this
      show k (a • w) = a * (k (σ w • w) / σ w)
      rw [this]
      have := (hσ0 w).ne'
      field_simp
  have hKs : ∀ (a : ℝ) (w : E), 0 < a → K (a • w) = a * K w := by
    intro a w ha
    have h1 := hK w (σ (a • w) * a) (by positivity) (by rw [mul_smul]; exact hσm _)
    rw [mul_smul, hK (a • w) _ (hσ0 _) (hσm _), mul_assoc] at h1
    exact mul_left_cancel₀ (hσ0 _).ne' h1
  have hKadd : ∀ u v : E, K (u + v) = K u + K v := by
    intro u v
    obtain ⟨a, ha, hau, hav, hauv⟩ : ∃ a : ℝ, 0 < a ∧ a • u ∈ ball (0 : E) δ ∧
        a • v ∈ ball (0 : E) δ ∧ (2⁻¹ * a) • (u + v) ∈ ball (0 : E) δ := by
      refine ⟨δ / 2 / (‖u‖ + ‖v‖ + 1), by positivity, ?_, ?_, ?_⟩ <;>
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] <;>
        rw [← lt_div_iff₀' (by positivity)] <;>
        field_simp <;> nlinarith [norm_nonneg u, norm_nonneg v, norm_add_le u v]
    have := hmid _ hau _ hav
    rw [← smul_add, smul_smul, hK _ _ (by positivity) hauv, hK u a ha hau, hK v a ha hav] at this
    have := mul_left_cancel₀ ha.ne' (show a * K (u + v) = a * (K u + K v) by linarith)
    exact this
  have hK0 : K 0 = 0 := by linarith [(show K (0 + 0) = K 0 + K 0 from hKadd 0 0),
    (show K (0 + 0) = K 0 by rw [add_zero])]
  let KL : E →ₗ[ℝ] ℝ :=
    { toFun := K
      map_add' := hKadd
      map_smul' := fun a w => by
        rcases lt_trichotomy a 0 with ha | rfl | ha
        · have h1 := hKs (-a) w (neg_pos.2 ha)
          have h2 := hKadd (a • w) ((-a) • w)
          rw [← add_smul, add_neg_cancel, zero_smul, hK0, h1] at h2
          simp only [RingHom.id_apply, smul_eq_mul]
          linarith
        · simp [hK0]
        · simpa using hKs a w ha }
  refine ⟨δ, hδ, ψ, KL.toContinuousLinearMap, hψ0, hψc, ?_, fun w hw =>
    ⟨(hgeo w (hball hw)).1, (hgeo w (hball hw)).2, ?_⟩⟩
  · exact hψd.congr_fderiv (by ext v; simp)
  · have h1 := hK w 1 one_pos (by simpa using hw)
    rw [one_smul, one_mul] at h1
    show f (X (y, w)) = f y + K w + g y w w / 2
    rw [← h1, hk]
    ring

/-- A continuous function that is quadratic along geodesics is smooth. -/
theorem contDiffOn (hq : IsQuadraticAlongGeodesics g U f) (hg : IsMetricOn g U)
    (hf : ContinuousOn f U) : ContDiffOn ℝ ∞ f U := by
  intro z hz
  obtain ⟨δ, hδ, ψ, L, hψ0, hψc, hψd, hw⟩ := hq.exists_expansion hg hf hz
  have hψd' : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 :=
    hψd.congr_fderiv (by ext v; simp)
  set φ := hψc.localInverse hψd' (by simp)
  have hφ : ContDiffAt ℝ ∞ φ z := by simpa [hψ0] using hψc.to_localInverse hψd' (by simp)
  have hφ0 : φ z = 0 := by simpa [hψ0] using hψc.localInverse_apply_image hψd' (by simp)
  have hinv : ∀ᶠ v in 𝓝 z, ψ (φ v) = v := by
    have := (hψc.hasStrictFDerivAt' hψd' (by simp)).eventually_right_inverse
    rwa [hψ0] at this
  have he : f =ᶠ[𝓝 z] fun v => f z + L (φ v) + g z (φ v) (φ v) / 2 := by
    filter_upwards [hinv, hφ.continuousAt.eventually (isOpen_ball.mem_nhds
      (show φ z ∈ ball (0 : E) δ by rw [hφ0]; exact mem_ball_self hδ))] with v hv hvb
    rw [← (hw _ hvb).2.2, hv]
  refine (ContDiffAt.congr_of_eventuallyEq ?_ he).contDiffWithinAt
  exact (contDiffAt_const.add (L.contDiff.contDiffAt.comp z hφ)).add
    ((((g z).contDiff.contDiffAt.comp z hφ).clm_apply hφ).div_const 2)

/-- The Hessian of a function that is quadratic along geodesics is the metric. -/
theorem fderiv_fderiv (hq : IsQuadraticAlongGeodesics g U f) (hg : IsMetricOn g U)
    (hf : ContinuousOn f U) (hy : y ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ f) y u v = g y u v + fderiv ℝ f y (christoffel g y u v) := by
  have hs : ContDiffOn ℝ ∞ f U := hq.contDiffOn hg hf
  obtain ⟨δ, hδ, ψ, L, hψ0, -, -, hw⟩ := hq.exists_expansion hg hf hy
  set H := fderiv ℝ (fderiv ℝ f) y
  have hfd : ∀ z ∈ U, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hs.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hfd2 : HasFDerivAt (fderiv ℝ f) H y :=
    (((hs.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have hdiag : ∀ w ∈ ball (0 : E) δ,
      H w w = g y w w + fderiv ℝ f y (christoffel g y w w) := fun w hwb => by
    obtain ⟨hc, hd, -⟩ := hw w hwb
    set c : ℝ → E := fun t => ψ (t • w) with hcdef
    have hc0 : c 0 = y := by simp [hcdef, hψ0]
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hd1 : ∀ t ∈ Ioo (-1 : ℝ) 2,
        HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c t) (deriv c t)) t := fun t ht =>
      (hfd _ (hc.mem t ht)).comp_hasDerivAt t (hc.hasDerivAt t ht)
    have hd2 : HasDerivAt (fun t => fderiv ℝ f (c t) (deriv c t))
        (H w w + fderiv ℝ f y (-christoffel g y w w)) 0 := by
      have e1 : HasDerivAt (fun t => fderiv ℝ f (c t)) (H w) 0 := by
        have hfd2' : HasFDerivAt (fderiv ℝ f) H (c 0) := by rw [hc0]; exact hfd2
        simpa [hd, Function.comp_def] using hfd2'.comp_hasDerivAt 0 (hc.hasDerivAt 0 h0)
      simpa [hc0, hd] using e1.clm_apply (hc.hasDerivAt_deriv 0 h0)
    -- near time zero the function is the polynomial of the expansion
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (c t) = f y + t * L w + t ^ 2 * g y w w / 2 := by
      filter_upwards [(continuous_id.smul continuous_const).continuousAt.eventually
        (isOpen_ball.mem_nhds (show (id (0 : ℝ)) • w ∈ ball (0 : E) δ by
          simpa using hδ))] with t ht
      have := (hw (t • w) ht).2.2
      simp only [map_smul, smul_apply, smul_eq_mul] at this
      show f (ψ (t • w)) = _
      rw [this]
      ring
    have hpoly : (fun t => fderiv ℝ f (c t) (deriv c t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => L w + t * g y w w := by
      filter_upwards [hev.eventually_nhds, Ioo_mem_nhds h0.1 h0.2] with t ht htI
      have e : HasDerivAt (fun t : ℝ => f y + t * L w + t ^ 2 * g y w w / 2)
          (L w + t * g y w w) t := by
        refine ((((hasDerivAt_id t).mul_const (L w)).const_add (f y)).add
          (((hasDerivAt_pow 2 t).mul_const (g y w w)).div_const 2)).congr_deriv ?_
        simp; ring
      exact (hd1 t htI).unique (e.congr_of_eventuallyEq ht)
    have := (hd2.congr_of_eventuallyEq hpoly.symm).unique
      (((hasDerivAt_id (0 : ℝ)).mul_const (g y w w)).const_add (L w))
    simp only [map_neg, one_mul] at this
    linarith
  have hdiag' : ∀ w, H w w = g y w w + fderiv ℝ f y (christoffel g y w w) := fun w => by
    set s : ℝ := δ / 2 / (‖w‖ + 1) with hsdef
    have hs0 : 0 < s := by positivity
    have := hdiag (s • w) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hsdef, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w])
    simp only [← christoffelCLM_apply, map_smul, smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ (mul_pos hs0 hs0).ne' (by linear_combination this)
  have hH : ∀ a b, H a b = H b a := ((hs.contDiffAt (hg.isOpen.mem_nhds hy)).of_le
    (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) |>.eq
  have hsum := hdiag' (u + v)
  have h1 := hdiag' u
  have h2 := hdiag' v
  simp only [← christoffelCLM_apply, map_add, add_apply] at hsum h1 h2 ⊢
  rw [hg.christoffelCLM_comm y v u, hg.symm y v u, hH v u] at hsum
  linarith

end IsQuadraticAlongGeodesics

/-- If the Hessian of `f` is a constant multiple of the metric, the curvature tensor takes its
values in the kernel of the differential of `f`. -/
theorem fderiv_curvature_eq_zero (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) {κ : ℝ}
    (hh : ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fderiv ℝ f) z u v = κ * g z u v + fderiv ℝ f z (christoffel g z u v))
    (hy : y ∈ U) (u v w : E) : fderiv ℝ f y (curvature g y u v w) = 0 := by
  set C := christoffelCLM g
  set D := fderiv ℝ C y
  set F := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y
  have hCd : HasFDerivAt C D y := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hat : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
    (hf.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    (hat.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fderiv ℝ (fderiv ℝ f)) F y :=
    ((hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ a b c, F a b c = κ * fderiv ℝ g y a b c +
      (fderiv ℝ f y (D a b c) + fderiv ℝ (fderiv ℝ f) y a (C y b c)) := fun a b c => by
    have hl := (h3.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const c y)
    have e1 := (hgd.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const c y)
    have e2 := h1.clm_apply ((hCd.clm_apply (hasFDerivAt_const b y)).clm_apply
      (hasFDerivAt_const c y))
    have := congrArg (fun L : E →L[ℝ] ℝ => L a) (hl.unique (((e1.const_mul κ).add e2).congr_of_eventuallyEq
      (eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => hh z hz b c)))
    simpa using this
  have hsym : ∀ a b, F a b = F b a :=
    ((hat.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq
  have k1 := key u v w
  rw [hsym u v, key v u w, hh y hy, hh y hy,
    fderiv_eq_christoffel hg.symm (hg.isInvertible hy),
    fderiv_eq_christoffel hg.symm (hg.isInvertible hy)] at k1
  rw [hg.curvature_eq hy]
  simp only [← christoffelCLM_apply, map_add, map_sub] at k1 ⊢
  rw [hg.christoffelCLM_comm y v u] at k1
  linarith [k1]

end Riemannian
